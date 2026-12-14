module
public import MomentFunctionExists
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
@[expose] public section
namespace PrimeShifts
open Finset Set Metric
open scoped ContDiff

/-- A smooth simplex cutoff, equal to one on the initial interval. -/
theorem exists_simplex_cutoff (β ρ : ℝ) (hβ : 0 < β) (hβρ : β < ρ) :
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

/-- The product/cutoff test family is smooth, compactly supported, and
vanishes outside the target simplex on the nonnegative orthant. -/
theorem smooth_simplex_test_family (j : ℕ) (w χ : ℝ → ℝ) (ρ : ℝ)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0) :
    let f : (Fin j → ℝ) → ℝ := fun t => (-1:ℝ)^j * χ (∑ i, t i) * ∏ i, w (t i)
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      ∀ t, (∀ i, 0 ≤ t i) → ρ ≤ ∑ i, t i → f t = 0 := by
  classical
  dsimp only
  have hsum : ContDiff ℝ ∞ (fun t : Fin j → ℝ => ∑ i, t i) := by
    apply ContDiff.sum
    intro i hi
    exact contDiff_apply ℝ (fun _ : Fin j => ℝ) i
  have hprod : ContDiff ℝ ∞ (fun t : Fin j → ℝ => ∏ i, w (t i)) := by
    apply contDiff_prod
    intro i hi
    exact hw.comp (contDiff_apply ℝ (fun _ : Fin j => ℝ) i)
  constructor
  · exact (contDiff_const.mul (hχ.comp hsum)).mul hprod
  constructor
  · let C : Set (Fin j → ℝ) := Set.univ.pi (fun _ => tsupport w)
    have hC : IsCompact C := isCompact_univ_pi (fun _ => hwcompact)
    apply HasCompactSupport.intro hC
    intro t ht
    by_contra hn
    apply ht
    intro i hi
    have hwi : w (t i) ≠ 0 := by
      intro hz
      have hp : (∏ i, w (t i)) = 0 := Finset.prod_eq_zero (mem_univ i) hz
      exact hn (by rw [hp, mul_zero])
    exact subset_tsupport w hwi
  · intro t ht hs
    have hsum0 : 0 ≤ ∑ i, t i := Finset.sum_nonneg (fun i hi => ht i)
    rw [hcut _ (by rw [abs_of_nonneg hsum0]; exact hs), mul_zero, zero_mul]

/-- The manuscript's scaled g and simplex cutoff provide a smooth compact
family simultaneously for every dimension j. -/
theorem exists_cancellation_test_family (β ρ Λ K : ℝ)
    (hβ : 0 < β) (hβρ : β < ρ) (hΛ : 0 < Λ) (hK : 0 < K) :
    ∃ g χ : ℝ → ℝ,
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ (∀ u, 0 ≤ g u) ∧
      (∃ r : ℝ, 0 < r ∧ ∀ u, u < r → g u = 0) ∧
      (∫ u, g u) = Real.sqrt Λ ∧ (∫ u, (g u)^2) = 1 ∧
      (∫ u, u*(g u)^2) < β/2 ∧
      ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, |x| ≤ β → χ x = 1) ∧ (∀ x, ρ ≤ |x| → χ x = 0) ∧
      ∀ j : ℕ, let w := fun u : ℝ => K / Real.sqrt Λ * g (K*u)
        let f : (Fin j → ℝ) → ℝ := fun t => (-1:ℝ)^j * χ (∑ i, t i) * ∏ i, w (t i)
        ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
        ∀ t, (∀ i, 0 ≤ t i) → ρ ≤ ∑ i, t i → f t = 0 := by
  obtain ⟨g,hg,hgc,hgn,hgv,hgm,hg2,hg1⟩ := exists_cancellation_function Λ β hΛ hβ
  obtain ⟨χ,hχ,hχc,hχb,hχone,hχzero⟩ := exists_simplex_cutoff β ρ hβ hβρ
  refine ⟨g,χ,hg,hgc,hgn,hgv,hgm,hg2,hg1,hχ,hχb,hχone,hχzero,?_⟩
  intro j
  let w : ℝ → ℝ := fun u => K / Real.sqrt Λ * g (K*u)
  have hw : ContDiff ℝ ∞ w := contDiff_const.mul (hg.comp (contDiff_const.mul contDiff_id))
  have hws : HasCompactSupport w := by
    have hsc : HasCompactSupport (fun u : ℝ => g (K*u)) := by
      simpa only [smul_eq_mul] using hgc.comp_smul (ne_of_gt hK)
    exact hsc.mul_left
  exact smooth_simplex_test_family j w χ ρ hw hws hχ hχzero

#print axioms exists_cancellation_test_family
#print axioms exists_simplex_cutoff
#print axioms smooth_simplex_test_family
end PrimeShifts
