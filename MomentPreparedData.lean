module
public import MomentChooseDimension
public import MomentTestSymmetry
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff Topology

/-- One choice of the manuscript's smooth tests and a positive dimension
satisfies both the test hypotheses and the numerical cancellation budget. -/
theorem exists_prepared_cancellation_data (Λ β ρ C : ℝ) (G : ℝ → ℝ)
    (hΛ : 0 < Λ) (hβ : 0 < β) (hβρ : β < ρ) :
    ∃ (g χ : ℝ → ℝ) (B : ℝ) (M : ℕ),
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ (∀ u, 0 ≤ g u) ∧
      (∃ r : ℝ, 0 < r ∧ ∀ u, u < r → g u = 0) ∧
      (∫ u, g u) = Real.sqrt Λ ∧ (∫ u, (g u)^2) = 1 ∧
      (∫ u, u * (g u)^2) < β/2 ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, |x| ≤ β → χ x = 1) ∧ (∀ x, ρ ≤ |x| → χ x = 0) ∧
      0 ≤ B ∧ (∀ s t, |χ s - χ t| ≤ B*|s-t|) ∧ 0 < M ∧
      (∫ x : ℝ in Ioi 0, (deriv G x)^2) *
        (C * (((B / ((M:ℝ)*Real.sqrt Λ)) * ∫ u, |u| * g u)^2 +
          (1/2:ℝ)^(M/2))) < 1/4 := by
  obtain ⟨g,hg,hgc,hgn,hgv,hgm,hgs,hfirst⟩ := exists_cancellation_function Λ β hΛ hβ
  obtain ⟨χ,hχ,hχc,hχb,hχone,hχzero⟩ := exists_simplex_cutoff β ρ hβ hβρ
  obtain ⟨B,hB,hlip⟩ := smooth_compact_cutoff_lipschitz χ hχ hχc
  obtain ⟨M,hM,hsmall⟩ := exists_cancellation_dimension
    (∫ x : ℝ in Ioi 0, (deriv G x)^2) C B (Real.sqrt Λ) (∫ u, |u| * g u)
    (1/4) (by norm_num)
  exact ⟨g,χ,B,M,hg,hgc,hgn,hgv,hgm,hgs,hfirst,hχ,hχc,hχb,hχone,hχzero,hB,hlip,hM,hsmall⟩

#print axioms exists_prepared_cancellation_data
end PrimeShifts
