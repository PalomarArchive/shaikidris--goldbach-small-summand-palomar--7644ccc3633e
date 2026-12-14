module
public import MomentContraction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
@[expose] public section
namespace PrimeShifts
open MeasureTheory

/-- Averaging a Lipschitz cutoff over shifts of scale 1/K changes its
value by at most its Lipschitz constant times the first absolute moment.
This is the bracket estimate used in the cancellation construction. -/
theorem cutoff_shift_average_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (χ : ℝ → ℝ) (B K x : ℝ) (hK : 0 < K)
    (hlip : ∀ s t, |χ s - χ t| ≤ B * |s-t|)
    (hχ : Integrable (fun u => χ (x + u/K)) μ)
    (hfirst : Integrable (fun u => |u|) μ) :
    |χ x - ∫ u, χ (x + u/K) ∂μ| ≤ (B/K) * ∫ u, |u| ∂μ := by
  have heq : χ x - ∫ u, χ (x + u/K) ∂μ =
      ∫ u, (χ x - χ (x + u/K)) ∂μ := by
    rw [integral_sub (integrable_const _) hχ]
    simp
  rw [heq]
  have hbound : ∀ u : ℝ, ‖χ x - χ (x + u/K)‖ ≤ (B/K)*|u| := by
    intro u
    have h := hlip x (x + u/K)
    rw [Real.norm_eq_abs] 
    calc
      |χ x - χ (x + u/K)| ≤ B * |x-(x+u/K)| := h
      _ = (B/K)*|u| := by
        rw [show x-(x+u/K) = -(u/K) by ring, abs_neg, abs_div,
          abs_of_pos hK]
        ring
  have hh := norm_integral_le_of_norm_le (hfirst.const_mul (B/K))
    (Filter.Eventually.of_forall hbound)
  rw [Real.norm_eq_abs] at hh
  calc
    _ ≤ ∫ u, (B/K)*|u| ∂μ := hh
    _ = _ := integral_const_mul _ _

#print axioms cutoff_shift_average_bound
end PrimeShifts
