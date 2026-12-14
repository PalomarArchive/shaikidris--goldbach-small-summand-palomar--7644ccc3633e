module
public import MomentFourthCutoff
public import MomentPairExtension
public import CorrelationPrimeTransfer
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
@[expose] public section
namespace PrimeShifts
open Finset Set Filter MeasureTheory
open scoped ContDiff SchwartzMap Topology

/-- Smooth compact orthant tests can be paired while adding their simplex
support budgets. -/
theorem pair_compact_simplex_extensions {j k : ℕ}
    (F1 : (Fin j → ℝ) → ℝ) (F2 : (Fin k → ℝ) → ℝ) (σ τ : ℝ)
    (hF1 : ContDiff ℝ ∞ F1) (hF1c : HasCompactSupport F1)
    (hF2 : ContDiff ℝ ∞ F2) (hF2c : HasCompactSupport F2)
    (hF1s : ∀ t, (∀ i, 0 ≤ t i) → σ < ∑ i, t i → F1 t = 0)
    (hF2s : ∀ t, (∀ i, 0 ≤ t i) → τ < ∑ i, t i → F2 t = 0) :
    ∃ F : (Fin (j+k) → ℝ) → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ t, (∀ i, 0 ≤ t i) → σ+τ < ∑ i, t i → F t = 0) ∧
      ∀ t, F t = F1 (fun i => t (Fin.castAdd k i)) * F2 (fun i => t (Fin.natAdd j i)) := by
  classical
  let left : (Fin (j+k) → ℝ) → (Fin j → ℝ) := fun t i => t (Fin.castAdd k i)
  let right : (Fin (j+k) → ℝ) → (Fin k → ℝ) := fun t i => t (Fin.natAdd j i)
  let F : (Fin (j+k) → ℝ) → ℝ := fun t => F1 (left t) * F2 (right t)
  have hl : ContDiff ℝ ∞ left := by
    apply contDiff_pi.mpr
    intro i
    exact contDiff_apply ℝ (fun _ : Fin (j+k) => ℝ) (Fin.castAdd k i)
  have hr : ContDiff ℝ ∞ right := by
    apply contDiff_pi.mpr
    intro i
    exact contDiff_apply ℝ (fun _ : Fin (j+k) => ℝ) (Fin.natAdd j i)
  have hFc : HasCompactSupport F := by
    let C : Set (Fin (j+k) → ℝ) :=
      (tsupport F1 ×ˢ tsupport F2).image (fun q => Fin.append q.1 q.2)
    have hC : IsCompact C := (hF1c.prod hF2c).image (Fin.continuous_append j k)
    apply HasCompactSupport.intro hC
    intro t ht
    by_contra hn
    have hn' : F1 (left t) ≠ 0 ∧ F2 (right t) ≠ 0 := mul_ne_zero_iff.mp hn
    apply ht
    refine ⟨(left t, right t), ⟨subset_tsupport F1 hn'.1, subset_tsupport F2 hn'.2⟩, ?_⟩
    exact Fin.append_castAdd_natAdd
  refine ⟨F,(hF1.comp hl).mul (hF2.comp hr),hFc,?_,fun _ => rfl⟩
  intro t ht hs
  rw [Fin.sum_univ_add] at hs
  by_cases h1 : σ < ∑ i : Fin j, t (Fin.castAdd k i)
  · have hz := hF1s (left t) (fun i => ht _) h1
    simp [F,hz]
  · have h2 : τ < ∑ i : Fin k, t (Fin.natAdd j i) := by linarith
    have hz := hF2s (right t) (fun i => ht _) h2
    simp [F,hz]

/-- A single smooth compact test extends all four concrete divisor blocks,
with total simplex support below 4ρ. -/
theorem exists_four_simplex_test_extension (M j k l m : ℕ)
    (w χ : ℝ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0) :
    ∃ F : (Fin ((j+k)+(l+m)) → ℝ) → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ t, (∀ i, 0 ≤ t i) → (ρ+ρ)+(ρ+ρ) < ∑ i, t i → F t = 0) ∧
      ∀ (L : ℝ), 0 < L → ∀ d : Fin ((j+k)+(l+m)) → ℕ,
        F (fun i => Real.log (d i) / L) =
          correlationPairTest
            (correlationPairTest (truncatedCumulativeSimplexTest M w χ L j)
              (truncatedCumulativeSimplexTest M w χ L k))
            (correlationPairTest (truncatedCumulativeSimplexTest M w χ L l)
              (truncatedCumulativeSimplexTest M w χ L m)) d := by
  obtain ⟨F1,hF1,hF1c,hF1s,hF1m⟩ := exists_paired_simplex_test_extension M j k w χ ρ hρ hw hwcompact hχ hcut
  obtain ⟨F2,hF2,hF2c,hF2s,hF2m⟩ := exists_paired_simplex_test_extension M l m w χ ρ hρ hw hwcompact hχ hcut
  obtain ⟨F,hF,hFc,hFs,hFm⟩ := pair_compact_simplex_extensions F1 F2 (ρ+ρ) (ρ+ρ) hF1 hF1c hF2 hF2c hF1s hF2s
  refine ⟨F,hF,hFc,hFs,?_⟩
  intro L hL d
  rw [hFm]
  rw [hF1m L hL, hF2m L hL]
  rfl

/-- Complex Euclidean extension of the four-block test. -/
theorem exists_four_complex_test_extension (M j k l m : ℕ)
    (w χ : ℝ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0) :
    ∃ F : EuclideanSpace ℝ (Fin ((j+k)+(l+m))) → ℂ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ t : Fin ((j+k)+(l+m)) → ℝ, (∀ i, 0 ≤ t i) → (ρ+ρ)+(ρ+ρ) < ∑ i, t i → F (WithLp.toLp 2 t) = 0) ∧
      ∀ (L : ℝ), 0 < L → ∀ d : Fin ((j+k)+(l+m)) → ℕ,
        F (WithLp.toLp 2 (fun i => Real.log (d i) / L)) =
          ((correlationPairTest
            (correlationPairTest (truncatedCumulativeSimplexTest M w χ L j)
              (truncatedCumulativeSimplexTest M w χ L k))
            (correlationPairTest (truncatedCumulativeSimplexTest M w χ L l)
              (truncatedCumulativeSimplexTest M w χ L m)) d : ℝ) : ℂ) := by
  obtain ⟨F,hF,hFc,hFs,hFm⟩ := exists_four_simplex_test_extension M j k l m w χ ρ hρ hw hwcompact hχ hcut
  let H : EuclideanSpace ℝ (Fin ((j+k)+(l+m))) → ℝ := fun z => F (WithLp.ofLp z)
  let Z : EuclideanSpace ℝ (Fin ((j+k)+(l+m))) → ℂ := fun z => (H z : ℂ)
  have hH : ContDiff ℝ ∞ H := hF.comp PiLp.contDiff_ofLp
  have hHc : HasCompactSupport H := by
    exact hFc.comp_homeomorph (PiLp.homeomorph 2 (fun _ : Fin ((j+k)+(l+m)) => ℝ))
  have hZ : ContDiff ℝ ∞ Z := Complex.ofRealCLM.contDiff.comp hH
  have hZc : HasCompactSupport Z := by
    change HasCompactSupport (Complex.ofRealCLM ∘ H)
    exact hHc.comp_left rfl
  refine ⟨Z,hZ,hZc,?_,?_⟩
  · intro t ht hs
    change ((F t : ℝ) : ℂ) = 0
    exact_mod_cast hFs t ht hs
  · intro L hL d
    change ((F (fun i => Real.log (d i) / L) : ℝ) : ℂ) = _
    exact_mod_cast hFm L hL d

/-- The uniform prime-source correlation estimate applies to the actual
four-block test, with its progression and coefficient bounds explicit. -/
theorem four_simplex_prime_correlation_of_progression_errors
    (M j k l m : ℕ) (w χ : ℝ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0) :
    ∃ W : 𝓢((Fin ((j+k)+(l+m)) → ℝ), ℂ), ∃ C : ℝ, ∃ b : ℕ, 0 ≤ C ∧
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin ((j+k)+(l+m)) → ℤ) (D : ℤ) (N : ℕ)
      (P : Finset ℕ) (Y B : ℝ) (E : ℕ → ℝ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ N → 0 < Y → 0 ≤ B →
      (∀ d ∈ boundedCorrelationTuples ((j+k)+(l+m)) N,
        |correlationPairTest
            (correlationPairTest (truncatedCumulativeSimplexTest M w χ L j) (truncatedCumulativeSimplexTest M w χ L k))
            (correlationPairTest (truncatedCumulativeSimplexTest M w χ L l) (truncatedCumulativeSimplexTest M w χ L m)) d| ≤ B) →
      (∀ q, 0 ≤ E q) → (∀ p ∈ P, p.Prime ∧ N < p) →
      (∀ q ∈ squarefreeCorrelationModuli N, ∀ a < q, a.Coprime q →
        |logPrimeResidue P q a - Y / q.totient| ≤ E q) →
      let S : ℂ := ∏' p : ℕ, singularPrimeFactor ((j+k)+(l+m)) h p
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      let main : ℂ := (scale*S) * ∫ y, W y * repeatedCoordinateKernel h y
      |divisorCorrelation P (boundedCorrelationTuples ((j+k)+(l+m)) N) h
        (correlationPairTest
            (correlationPairTest (truncatedCumulativeSimplexTest M w χ L j) (truncatedCumulativeSimplexTest M w χ L k))
            (correlationPairTest (truncatedCumulativeSimplexTest M w χ L l) (truncatedCumulativeSimplexTest M w χ L m))) / Y - main.re| ≤
        B * (∑ q ∈ squarefreeCorrelationModuli N,
          ((2 ^ ((j+k)+(l+m))) ^ q.primeFactors.card : ℕ) * E q) / Y +
          C * (Real.log L)^b * (‖scale‖ / Real.sqrt L) := by
  obtain ⟨F,hF,hFc,hFs,hFm⟩ := exists_four_complex_test_extension M j k l m w χ ρ hρ hw hwcompact hχ hcut
  obtain ⟨W,C,b,hC,hcorr⟩ := simplex_prime_correlation_of_progression_errors F hFc hF ((ρ+ρ)+(ρ+ρ)) hFs
  refine ⟨W,C,b,hC,?_⟩
  filter_upwards [hcorr, eventually_gt_atTop (0:ℝ)] with L hcorrL hL
  intro h D N P Y B E hD hDexp hnz hbound hN hY hB hFbound hE hP hAP
  apply hcorrL h D N P _ Y B E hD hDexp hnz hbound hN hY hB
  · intro d
    exact (hFm L hL d).symm
  · exact hFbound
  · exact hE
  · exact hP
  · exact hAP

/-- A single coefficient bound works for every positive logarithmic scale
and all tuples of a fixed four-block dimension. -/
theorem four_simplex_test_uniform_bound (M j k l m : ℕ) (w χ : ℝ → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ) (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (L : ℝ), 0 < L → ∀ d : Fin ((j+k)+(l+m)) → ℕ,
      |correlationPairTest
        (correlationPairTest (truncatedCumulativeSimplexTest M w χ L j) (truncatedCumulativeSimplexTest M w χ L k))
        (correlationPairTest (truncatedCumulativeSimplexTest M w χ L l) (truncatedCumulativeSimplexTest M w χ L m)) d| ≤ B := by
  obtain ⟨F,hF,hFc,_,hmatch⟩ := exists_four_complex_test_extension M j k l m w χ ρ hρ hw hwcompact hχ hcut
  obtain ⟨B,hB⟩ := hF.continuous.bounded_above_of_compact_support hFc
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro L hL d
  have hh := hB (WithLp.toLp 2 (fun i => Real.log (d i) / L))
  rw [hmatch L hL d, Complex.norm_real, Real.norm_eq_abs] at hh
  exact hh.trans (le_max_left _ _)

theorem four_simplex_correlation_uniform_coefficients
    (M j k l m : ℕ) (w χ : ℝ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0) :
    ∃ W : 𝓢((Fin ((j+k)+(l+m)) → ℝ), ℂ), ∃ C B : ℝ, ∃ b : ℕ, 0 ≤ C ∧ 0 ≤ B ∧
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin ((j+k)+(l+m)) → ℤ) (D : ℤ) (N : ℕ)
      (P : Finset ℕ) (Y : ℝ) (E : ℕ → ℝ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ N → 0 < Y →
      (∀ q, 0 ≤ E q) → (∀ p ∈ P, p.Prime ∧ N < p) →
      (∀ q ∈ squarefreeCorrelationModuli N, ∀ a < q, a.Coprime q →
        |logPrimeResidue P q a - Y / q.totient| ≤ E q) →
      let S : ℂ := ∏' p : ℕ, singularPrimeFactor ((j+k)+(l+m)) h p
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      let main : ℂ := (scale*S) * ∫ y, W y * repeatedCoordinateKernel h y
      |divisorCorrelation P (boundedCorrelationTuples ((j+k)+(l+m)) N) h
        (correlationPairTest
            (correlationPairTest (truncatedCumulativeSimplexTest M w χ L j) (truncatedCumulativeSimplexTest M w χ L k))
            (correlationPairTest (truncatedCumulativeSimplexTest M w χ L l) (truncatedCumulativeSimplexTest M w χ L m))) / Y - main.re| ≤
        B * (∑ q ∈ squarefreeCorrelationModuli N,
          ((2 ^ ((j+k)+(l+m))) ^ q.primeFactors.card : ℕ) * E q) / Y +
          C * (Real.log L)^b * (‖scale‖ / Real.sqrt L) := by
  obtain ⟨B,hB,hbound⟩ := four_simplex_test_uniform_bound M j k l m w χ ρ hρ hw hwcompact hχ hcut
  obtain ⟨W,C,b,hC,hcorr⟩ := four_simplex_prime_correlation_of_progression_errors M j k l m w χ ρ hρ hw hwcompact hχ hcut
  refine ⟨W,C,B,b,hC,hB,?_⟩
  filter_upwards [hcorr, eventually_gt_atTop (0:ℝ)] with L hcorrL hL
  intro h D N P Y E hD hDexp hnz hboundD hN hY hE hP hAP
  exact hcorrL h D N P Y B E hD hDexp hnz hboundD hN hY hB
    (fun d _ => hbound L hL d) hE hP hAP

#print axioms four_simplex_correlation_uniform_coefficients
#print axioms four_simplex_test_uniform_bound

#print axioms exists_four_complex_test_extension
#print axioms four_simplex_prime_correlation_of_progression_errors

#print axioms pair_compact_simplex_extensions
#print axioms exists_four_simplex_test_extension
end PrimeShifts
