module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

@[expose] public section

/-! # A sliding sum of squared increments at integer endpoints -/

namespace PrimeShifts
open Finset MeasureTheory Real

/-- Each increment of the primitive occurs in at most H windows. -/
theorem window_primitive_sum_le (F : ℕ → ℝ) {B : ℝ}
    (hF : ∀ n, 0 ≤ F n ∧ F n ≤ B) (l r H : ℕ) (hl : l ≤ r) :
    (∑ n ∈ Ioc l r, (F (n+H) - F n)) ≤ H * B := by
  induction H with
  | zero => simp
  | succ H ih =>
    have htel (u : ℕ) (hu : l ≤ u) :
        ∑ n ∈ Ioc l u, (F (n+H+1)-F (n+H)) = F (u+H+1) - F (l+H+1) := by
      induction u,hu using Nat.le_induction with
      | base => simp
      | succ u hu h =>
        rw [sum_Ioc_succ_top hu,h,show u+1+H=u+H+1 by omega]
        ring
    have hsplit (n : ℕ) : F (n+H.succ)-F n =
        (F (n+H)-F n)+(F (n+H+1)-F (n+H)) := by
      rw [show n+H.succ=n+H+1 by omega]
      ring
    simp_rw [hsplit]
    rw [sum_add_distrib,htel r hl,Nat.cast_succ]
    linarith only [ih,(hF (r+H+1)).2,(hF (l+H+1)).1]

/-- Integral Cauchy–Schwarz with an upper bound on the interval length. -/
theorem window_integral_sq_le (f : ℝ → ℂ) (hf : Continuous f) {a b D : ℝ}
    (hab : a ≤ b) (hD : 0 < D) (hlen : b-a ≤ D) :
    ‖∫ t in a..b, f t‖^2 ≤ D * ∫ t in a..b, ‖f t‖^2 := by
  let Z := ‖∫ t in a..b, f t‖
  have hZ : 0 ≤ Z := norm_nonneg _
  have h₁ : Z ≤ ∫ t in a..b, ‖f t‖ := intervalIntegral.norm_integral_le_integral_norm hab
  have h₂ : (∫ t in a..b, (2*Z*D)*‖f t‖) ≤
      ∫ t in a..b, D^2 * ‖f t‖^2 + Z^2 := by
    refine intervalIntegral.integral_mono_on hab ((continuous_const.mul hf.norm).intervalIntegrable _ _)
      ((continuous_const.mul (hf.norm.pow 2) |>.add continuous_const).intervalIntegrable _ _) ?_
    intro t _
    nlinarith only [sq_nonneg (D*‖f t‖-Z)]
  have ht : Continuous (fun t => D^2 * ‖f t‖^2) := continuous_const.mul (hf.norm.pow 2)
  rw [intervalIntegral.integral_add (ht.intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul] at h₂
  apply le_of_mul_le_mul_left _ hD
  change D*Z^2 ≤ _
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*Z*D by positivity),
    mul_le_mul_of_nonneg_right hlen (sq_nonneg Z)]

end PrimeShifts
