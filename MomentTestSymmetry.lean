module
public import MomentL2Lower
public import MomentDeletionIntegrable
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.MeanValue
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory
open scoped ContDiff NNReal

/-- The actual multivariate test is symmetric in all its coordinates. -/
theorem simplex_test_symmetric (j : ℕ) (w χ : ℝ → ℝ)
    (e : Equiv.Perm (Fin j)) (t : Fin j → ℝ) :
    ((-1:ℝ)^j * χ (∑ i, t (e i)) * ∏ i, w (t (e i))) =
      ((-1:ℝ)^j * χ (∑ i, t i) * ∏ i, w (t i)) := by
  rw [e.bijective.sum_comp (fun i => t i), e.bijective.prod_comp (fun i => w (t i))]

/-- The scaled test vanishes on every coordinate face and whenever any
coordinate lies below zero. -/
theorem scaled_simplex_test_vanish_face (j : ℕ) (g χ : ℝ → ℝ) (K Λ : ℝ)
    (hK : 0 < K) (hg : ∃ r : ℝ, 0 < r ∧ ∀ u, u < r → g u = 0)
    (t : Fin j → ℝ) (i : Fin j) (hi : t i ≤ 0) :
    (-1:ℝ)^j * χ (∑ i, t i) * ∏ i, (K / Real.sqrt Λ * g (K*t i)) = 0 := by
  obtain ⟨r,hr,hzero⟩ := hg
  have hterm : K / Real.sqrt Λ * g (K*t i) = 0 := by
    rw [hzero _ (by nlinarith), mul_zero]
  rw [Finset.prod_eq_zero (mem_univ i) hterm, mul_zero]

/-- Smooth compactly supported cutoffs have a finite Lipschitz constant. -/
theorem smooth_compact_cutoff_lipschitz (χ : ℝ → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s t, |χ s - χ t| ≤ B*|s-t| := by
  obtain ⟨C,hC⟩ := (hχ.continuous_deriv (by simp)).bounded_above_of_compact_support hc.deriv
  let B : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hbound : ∀ x, ‖deriv χ x‖₊ ≤ B := by
    intro x
    apply NNReal.coe_le_coe.mp
    change ‖deriv χ x‖ ≤ max C 0
    exact (hC x).trans (le_max_left _ _)
  have hlip : LipschitzWith B χ := lipschitzWith_of_nnnorm_deriv_le (hχ.differentiable (by simp)) hbound
  refine ⟨B, B.coe_nonneg, ?_⟩
  intro s t
  have hh := hlip.dist_le_mul s t
  simpa only [Real.dist_eq] using hh

/-- One choice of g, χ and a Lipschitz constant gives the complete
(A.7) L² and deletion inequalities for every j ≤ K. -/
theorem exists_cancellation_family_bounds (Λ β ρ : ℝ)
    (hΛ : 0 < Λ) (hβ : 0 < β) (hβρ : β < ρ) :
    ∃ (g χ : ℝ → ℝ) (B : ℝ), 0 ≤ B ∧ ∀ K : ℕ, 0 < K → ∀ j ≤ K,
      let w := fun u : ℝ => (K:ℝ) / Real.sqrt Λ * g ((K:ℝ)*u)
      let f : (n : ℕ) → (Fin n → ℝ) → ℝ :=
        fun n v => (-1:ℝ)^n * χ (∑ i, v i) * ∏ i, w (v i)
      ((K:ℝ)/Λ)^j / 2 ≤ ∫ t : Fin j → ℝ, (f j t)^2 ∧
      (∫ t : Fin j → ℝ, (f j t)^2) ≤ ((K:ℝ)/Λ)^j ∧
      (∫ t : Fin j → ℝ, (f j t + ∫ u : ℝ, f (j+1) (Fin.snoc t u))^2) ≤
        ((B / ((K:ℝ)*Real.sqrt Λ)) * ∫ u, |u| * g u)^2 * ((K:ℝ)/Λ)^j := by
  obtain ⟨g,hg,hgc,hgn,hgv,hgm,hg2,hg1⟩ := exists_cancellation_function Λ β hΛ hβ
  obtain ⟨χ,hχ,hχc,hχb,hχone,hχzero⟩ := exists_simplex_cutoff β ρ hβ hβρ
  obtain ⟨B,hB,hlip⟩ := smooth_compact_cutoff_lipschitz χ hχ hχc
  refine ⟨g,χ,B,hB,?_⟩
  intro K hK j hj
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  refine ⟨?_,?_,?_⟩
  · exact scaled_simplex_test_L2_lower j K g χ β ρ Λ hK hj hβ hΛ hg hgc hgv
      hgm hg2 hg1 hχ hχb hχone hχzero
  · exact scaled_simplex_test_L2_upper j g χ K Λ ρ hKr hΛ hg hgc hgm hg2 hχ hχb hχzero
  · exact scaled_simplex_deletion_L2_unconditional_integrability j g χ K Λ B hKr hΛ hB
      hgn hg hgc hχ hχb hgm hg2 hlip

#print axioms exists_cancellation_family_bounds
#print axioms smooth_compact_cutoff_lipschitz
#print axioms simplex_test_symmetric
#print axioms scaled_simplex_test_vanish_face
end PrimeShifts
