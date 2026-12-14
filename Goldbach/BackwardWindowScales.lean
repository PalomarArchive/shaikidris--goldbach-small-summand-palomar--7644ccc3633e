module
public import PrimeWindowPrimitive

@[expose] public section

/-! # A common dyadic grid for all backward windows on the prescribed block -/

namespace Goldbach
open PrimeShifts Real Filter

theorem backward_grid_eventually {η : ℝ} (hη : 0 < η) (hη' : η < 3/4) :
    ∀ᶠ X : ℝ in atTop,
      let Y := X^(3/4:ℝ)
      let h := ⌊X^η⌋₊
      let l := ⌊X⌋₊-(h+1)
      let r := ⌊X+Y⌋₊-(h+1)
      1 ≤ X ∧ 1 ≤ Y ∧ 4*Y ≤ X ∧ X^η/2 ≤ (h:ℝ) ∧ (h:ℝ) ≤ Y ∧
        h+1 ≤ ⌊X⌋₊ ∧ ((r-l:ℕ):ℝ) ≤ 2*Y ∧ PrimeWindowGrid (3*X/4) l r h := by
  filter_upwards [eventually_ge_atTop (16:ℝ),
    (tendsto_rpow_atTop hη).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (sub_pos.mpr hη')).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (show (0:ℝ)<1/4 by norm_num)).eventually_ge_atTop 8,
    tendsto_log_atTop.eventually_ge_atTop 2] with X hx he hd hq hlog
  let Y := X^(3/4:ℝ)
  let h := ⌊X^η⌋₊
  have hx₀ : 0 < X := by linarith
  have hY : 2*X^η ≤ Y := calc
    _ ≤ X^(3/4-η)*X^η := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = Y := by rw [← rpow_add hx₀,sub_add_cancel]
  have hy : 8*Y ≤ X := calc
    _ ≤ X^(1/4:ℝ)*Y := mul_le_mul_of_nonneg_right hq (by unfold Y; positivity)
    _ = X := by unfold Y; rw [← rpow_add hx₀,show (1/4+3/4:ℝ)=1 by norm_num,rpow_one]
  have hU : X ≤ 3*X/4 * 2 := by linarith
  have hu₀ : 0 < 3*X/4 := by linarith
  have hL : 1 ≤ log (3*X/4) := by
    have hh := log_le_log hx₀ hU
    rw [log_mul hu₀.ne' (by norm_num)] at hh
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have h₁ : (h:ℝ) ≤ X^η := Nat.floor_le (by positivity)
  have h₂ : X^η < (h:ℝ)+1 := Nat.lt_floor_add_one _
  have h₃ : h+1 ≤ ⌊X⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hb := Nat.floor_mono (show X ≤ X+Y by linarith)
  have he' := Nat.floor_le (show 0 ≤ X+Y by linarith)
  have hc : Y ≤ 2*(3*X/4)^(3/4:ℝ) := calc
    _ ≤ (3*X/4 * 2)^(3/4:ℝ) := rpow_le_rpow hx₀.le hU (by norm_num)
    _ = 2^(3/4:ℝ)*(3*X/4)^(3/4:ℝ) := by rw [mul_rpow hu₀.le (by norm_num),mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (rpow_le_self_of_one_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num)) (by positivity)
  refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,h₃,?_,
    by linarith,hL,Nat.sub_le_sub_right hb _,?_,?_,?_,by linarith⟩
  · rw [show ⌊X+Y⌋₊-(h+1)-(⌊X⌋₊-(h+1)) = ⌊X+Y⌋₊-⌊X⌋₊ by omega,Nat.cast_sub hb]
    linarith [Nat.lt_floor_add_one X]
  · exact_mod_cast (show 0 < (h:ℝ) by linarith)
  · rw [Nat.cast_sub h₃]
    push_cast
    linarith [Nat.lt_floor_add_one X]
  rw [Nat.cast_add,Nat.cast_sub (h₃.trans hb)]
  push_cast
  linarith

end Goldbach
