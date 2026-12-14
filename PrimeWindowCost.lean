module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

/-! # The common error scale for windows of length H -/

namespace PrimeShifts
open Finset Real

noncomputable def windowHeight (X : ℝ) := X^(2/3:ℝ)
noncomputable def windowRemainder (X : ℝ) := X^(1/3:ℝ) * (log X)^2

/-- The first summand pays for the signed zero sum once, the second for
the truncation error at both endpoints of each of the grid intervals. -/
noncomputable def windowCost (X : ℝ) (l r H : ℕ) :=
  (H:ℝ)^2 * windowHeight X * (log X)^2 + ((r-l:ℕ):ℝ) * windowRemainder X ^ 2

theorem window_height_bounds {X : ℝ} (hx : 8 ≤ X) :
    2 ≤ windowHeight X ∧ windowHeight X + 1 ≤ X ∧
    windowHeight X * X^(1/3:ℝ) = X := by
  have hx₀ : 0 < X := by linarith
  have ht : windowHeight X * X^(1/3:ℝ) = X := by
    unfold windowHeight
    rw [← rpow_add hx₀,show (2/3+1/3:ℝ)=1 by norm_num,rpow_one]
  have h₂ : 2 ≤ X^(1/3:ℝ) := by
    have hh := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 2^3)
      (show (2:ℝ)^3 ≤ X by linarith) (by norm_num : (0:ℝ) ≤ 1/3)
    rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)] at hh
    norm_num at hh
    exact hh
  have h₁ : 2 ≤ windowHeight X :=
    h₂.trans (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X) (by norm_num : (1:ℝ)/3 ≤ 2/3))
  exact ⟨h₁,by nlinarith,ht⟩

theorem window_cost_zero_le (X : ℝ) (l r H : ℕ) :
    (H:ℝ)^2 * windowHeight X * (log X)^2 ≤ windowCost X l r H :=
  le_add_of_nonneg_right (by positivity)

theorem window_cost_remainder_le {X : ℝ} (hx : 0 < X) (l r H : ℕ) :
    ((r-l:ℕ):ℝ) * windowRemainder X ^ 2 ≤ windowCost X l r H :=
  le_add_of_nonneg_left (by unfold windowHeight; positivity)

/-- Add a pointwise endpoint error to a controlled signed sum. -/
theorem window_cost_transfer {X : ℝ} {l r H : ℕ} {A B : ℝ} (hx : 0 < X)
    (f g : ℕ → ℂ)
    (hf : ∑ n ∈ Ioc l r, ‖f n‖^2 ≤ A * windowCost X l r H)
    (hg : ∀ n ∈ Ioc l r, ‖g n‖ ≤ ‖f n‖ + B * windowRemainder X) :
    ∑ n ∈ Ioc l r, ‖g n‖^2 ≤ (2*A+2*B^2) * windowCost X l r H := by
  have hh (n : ℕ) (hn : n ∈ Ioc l r) :
      ‖g n‖^2 ≤ 2 * ‖f n‖^2 + 2 * B^2 * windowRemainder X ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hg n hn) 2).trans ?_
    nlinarith only [sq_nonneg (‖f n‖ - B * windowRemainder X)]
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Ioc]
  linarith only [hf,mul_le_mul_of_nonneg_left (window_cost_remainder_le hx l r H) (sq_nonneg B)]

/-- Uniform bounds for both endpoints in the explicit formulas. -/
theorem window_endpoint_scales {X : ℝ} (hx : 8 ≤ X)
    {x : ℕ} (hx₁ : X ≤ x) (hx₂ : (x:ℝ) ≤ 2*X) :
    (x:ℝ)/windowHeight X ≤ 2*X^(1/3:ℝ) ∧
    log (x:ℝ) ≤ 2*log X ∧ (x:ℝ)^(1/4:ℝ) ≤ 2*X^(1/3:ℝ) := by
  have hx₀ : 0 < X := by linarith
  obtain ⟨ht,_,ht'⟩ := window_height_bounds hx
  refine ⟨(div_le_iff₀ (by linarith : 0 < windowHeight X)).mpr (by linarith),?_,?_⟩
  · refine (log_le_log (hx₀.trans_le hx₁) hx₂).trans ?_
    rw [log_mul (by norm_num) hx₀.ne']
    linarith only [log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ X)]
  calc
    _ ≤ (2*X)^(1/4:ℝ) := rpow_le_rpow (by positivity) hx₂ (by norm_num)
    _ = (2:ℝ)^(1/4:ℝ)*X^(1/4:ℝ) := mul_rpow (by norm_num) hx₀.le
    _ ≤ 2*X^(1/3:ℝ) := by
      have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num : (1:ℝ)/4 ≤ 1)
      rw [rpow_one] at hh
      exact mul_le_mul hh (rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by positivity)
        (by norm_num)

end PrimeShifts
