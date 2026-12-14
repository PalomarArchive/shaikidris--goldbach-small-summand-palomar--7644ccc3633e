module
public import MomentPairCorrelationReady
public import MomentCanonicalTestDefs
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory Set Metric
open scoped ContDiff SchwartzMap

/-- A smooth simplex cutoff, equal to one on the initial interval. -/
theorem light_exists_simplex_cutoff (β ρ : ℝ) (hβ : 0 < β) (hβρ : β < ρ) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, |x| ≤ β → χ x = 1) ∧ (∀ x, ρ ≤ |x| → χ x = 0) := by
  let χ : ContDiffBump (0:ℝ) := ⟨β,ρ,hβ,hβρ⟩
  refine ⟨χ,χ.contDiff,χ.hasCompactSupport,?_,?_,?_⟩
  · intro x; exact ⟨χ.nonneg,χ.le_one⟩
  · intro x hx
    apply χ.one_of_mem_closedBall
    simpa [Metric.mem_closedBall, Real.dist_eq] using hx
  · intro x hx
    have hn : x ∉ Metric.ball (0:ℝ) χ.rOut := by
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact not_lt_of_ge hx
    have hn' : x ∉ Function.support χ := by rwa [χ.support_eq]
    simpa only [Function.mem_support, not_ne_iff] using hn'

/-- The cumulative orthant integral of a smooth compactly supported function
is smooth: it is the convolution with the negative-orthant indicator. -/
theorem lightOrthant_contDiff {j : ℕ} (f : (Fin j → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f) :
    ContDiff ℝ ∞ (orthantCumulative f) := by
  classical
  let C : Set (Fin j → ℝ) := {x | ∀ i, x i ≤ 0}
  have hC : MeasurableSet C := by
    have h : C = ⋂ i : Fin j, {x : Fin j → ℝ | x i ≤ 0} := by
      ext x
      simp [C]
    rw [h]
    exact MeasurableSet.iInter (fun i => (isClosed_le (continuous_apply i) continuous_const).measurableSet)
  let g : (Fin j → ℝ) → ℝ := C.indicator (fun _ => 1)
  have hg : LocallyIntegrable g volume := by
    exact (locallyIntegrable_const (1:ℝ)).indicator hC
  have hconv : ContDiff ℝ ∞ (convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume) :=
    hcompact.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hf hg
  have heq : orthantCumulative f = convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume := by
    funext t
    unfold orthantCumulative
    rw [convolution_def]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [] with u
    have hc : t-u ∈ C ↔ ∀ i, t i ≤ u i := by
      simp only [C, Set.mem_setOf_eq, Pi.sub_apply, sub_nonpos]
    by_cases hu : ∀ i, t i ≤ u i
    · have hcu : t-u ∈ C := hc.mpr hu
      simp [hu, g, Set.indicator_of_mem hcu]
    · have hcu : t-u ∉ C := fun hh => hu (hc.mp hh)
      simp [hu, g, Set.indicator_of_notMem hcu]
  rw [heq]
  exact hconv

/-- A simplex-supported integrand has a cumulative integral supported on the
same nonnegative simplex. -/
theorem lightOrthant_simplex_support {j : ℕ} (f : (Fin j → ℝ) → ℝ)
    (ρ : ℝ) (hSupport : ∀ u, (∀ i, 0 ≤ u i) → ρ ≤ ∑ i, u i → f u = 0)
    (t : Fin j → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : ρ ≤ ∑ i, t i) :
    orthantCumulative f t = 0 := by
  classical
  unfold orthantCumulative
  apply MeasureTheory.integral_eq_zero_of_ae
  filter_upwards [] with u
  by_cases hu : ∀ i, t i ≤ u i
  · have hnonneg : ∀ i, 0 ≤ u i := fun i => (ht i).trans (hu i)
    have hsum : (∑ i, t i) ≤ ∑ i, u i := Finset.sum_le_sum (fun i hi => hu i)
    simp [hu, hSupport u hnonneg (hs.trans hsum)]
  · simp [hu]

/-- A smooth simplex-supported function's cumulative integral has a smooth
compact extension that agrees on the entire nonnegative orthant and retains
the simplex support condition there. -/
theorem exists_lightOrthant_smooth_compact_extension {j : ℕ}
    (f : (Fin j → ℝ) → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f)
    (hSupport : ∀ u, (∀ i, 0 ≤ u i) → ρ ≤ ∑ i, u i → f u = 0) :
    ∃ F : (Fin j → ℝ) → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ t, (∀ i, 0 ≤ t i) → F t = orthantCumulative f t) ∧
      (∀ t, (∀ i, 0 ≤ t i) → ρ ≤ ∑ i, t i → F t = 0) := by
  classical
  obtain ⟨b,hb,hbc,_,hone,_⟩ := light_exists_simplex_cutoff ρ (ρ+1) hρ (by linarith)
  let B : (Fin j → ℝ) → ℝ := fun t => ∏ i, b (t i)
  let F : (Fin j → ℝ) → ℝ := fun t => B t * orthantCumulative f t
  have hB : ContDiff ℝ ∞ B := by
    dsimp [B]
    apply contDiff_prod
    intro i hi
    exact hb.comp (contDiff_apply ℝ (fun _ : Fin j => ℝ) i)
  have hBc : HasCompactSupport B := by
    let C : Set (Fin j → ℝ) := Set.univ.pi (fun _ => tsupport b)
    have hC : IsCompact C := isCompact_univ_pi (fun _ => hbc)
    apply HasCompactSupport.intro hC
    intro t ht
    by_contra hn
    apply ht
    intro i hi
    have hbi : b (t i) ≠ 0 := by
      intro hz
      have hp : B t = 0 := Finset.prod_eq_zero (mem_univ i) hz
      exact hn hp
    exact subset_tsupport b hbi
  refine ⟨F, hB.mul (lightOrthant_contDiff f hf hcompact), hBc.mul_right, ?_, ?_⟩
  · intro t ht
    by_cases hz : ρ ≤ ∑ i, t i
    · have hc := lightOrthant_simplex_support f ρ hSupport t ht hz
      simp [F,hc]
    · have hB1 : B t = 1 := by
        dsimp [B]
        apply Finset.prod_eq_one
        intro i hi
        apply hone
        rw [abs_of_nonneg (ht i)]
        have hle : t i ≤ ∑ i, t i := Finset.single_le_sum (fun i hi => ht i) (mem_univ i)
        linarith
      simp [F,hB1]
  · intro t ht hs
    have hc := lightOrthant_simplex_support f ρ hSupport t ht hs
    simp [F,hc]


theorem existsPaired_correlation_weight_faces {j k : ℕ}
    (f : (Fin j → ℝ) → ℝ) (g : (Fin k → ℝ) → ℝ)
    (ρ σ : ℝ) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hfs : ∀ u, (∀ q, 0 ≤ u q) → ρ ≤ ∑ q, u q → f u = 0)
    (hgs : ∀ u, (∀ q, 0 ≤ u q) → σ ≤ ∑ q, u q → g u = 0) :
    ∃ (F : EuclideanSpace ℝ (Fin (j+k)) → ℂ) (W : 𝓢((Fin (j+k) → ℝ), ℂ)),
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ v : Fin (j+k) → ℝ, (∀ q, 0 ≤ v q) → F (WithLp.toLp 2 v) =
        ((∫ u : Fin j → ℝ, if ∀ q, v (Fin.castAdd k q) ≤ u q then f u else 0) : ℂ) *
        ((∫ u : Fin k → ℝ, if ∀ q, v (Fin.natAdd j q) ≤ u q then g u else 0) : ℂ)) ∧
      (∀ x : Fin (j+k) → ℝ,
        F (WithLp.toLp 2 x) = ∫ y : Fin (j+k) → ℝ,
          Complex.exp ((-(∑ i, (x i : ℂ))) -
            ((inner ℝ (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (j+k)))
              (WithLp.toLp 2 x) : ℝ) : ℂ) * Complex.I) * W y) ∧
      (∀ (v : Fin (j+k) → ℝ) (i : Fin j), (∀ q, 0 ≤ v q) → v (Fin.castAdd k i) = 0 →
        (∃ r : ℝ, 0 < r ∧ ∀ u, u i < r → f u = 0) →
        (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y (Fin.castAdd k i) : ℂ))) = 0) ∧
      (∀ (v : Fin (j+k) → ℝ) (i : Fin k), (∀ q, 0 ≤ v q) → v (Fin.natAdd j i) = 0 →
        (∃ r : ℝ, 0 < r ∧ ∀ u, u i < r → g u = 0) →
        (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y (Fin.natAdd j i) : ℂ))) = 0) := by
  obtain ⟨F1,hF1,hF1c,hmatch1,_⟩ := exists_lightOrthant_smooth_compact_extension f ρ hρ hf hfc hfs
  obtain ⟨F2,hF2,hF2c,hmatch2,_⟩ := exists_lightOrthant_smooth_compact_extension g σ hσ hg hgc hgs
  exact constructedPairedTest_correlation_weight_faces f g F1 F2 hF1 hF1c hF2 hF2c hmatch1 hmatch2

#print axioms existsPaired_correlation_weight_faces
#print axioms exists_lightOrthant_smooth_compact_extension
end PrimeShifts
