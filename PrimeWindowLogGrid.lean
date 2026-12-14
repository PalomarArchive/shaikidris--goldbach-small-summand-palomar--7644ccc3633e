module
public import PrimeWindowIntegral

@[expose] public section

/-! # A common Gaussian bound for all integer starts of an additive window -/

namespace PrimeShifts
open Finset MeasureTheory Real

theorem window_log_grid_integral_le (f : ℝ → ℂ) (hf : Continuous f)
    (hg : Integrable (fun v : ℝ => exp (-v^2) * ‖f v‖^2))
    (X : ℝ) (l r H : ℕ) (hx : 0 < X) (hl : l ≤ r) (hh : 0 < H)
    (hlo : X ≤ (l:ℝ)+1) (hhi : ((r+H:ℕ):ℝ) ≤ 2*X) :
    (∑ n ∈ Ioc l r, ‖∫ v in log ((n:ℝ)/X)..log (((n+H:ℕ):ℝ)/X), f v‖^2) ≤
      ((H:ℝ)/X*exp 1) * (H * ∫ v : ℝ, exp (-v^2) * ‖f v‖^2) := by
  let G := fun v : ℝ => exp (-v^2) * ‖f v‖^2
  let F := fun n : ℕ => ∫ v in Set.Iic (log ((n:ℝ)/X)), G v
  have gpos (v : ℝ) : 0 ≤ G v := by unfold G; positivity
  have hF (n : ℕ) : 0 ≤ F n ∧ F n ≤ ∫ v : ℝ, G v :=
    ⟨integral_nonneg gpos,setIntegral_le_integral hg (Filter.Eventually.of_forall gpos)⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (window_primitive_sum_le F hF l r H hl) (by positivity : 0 ≤ (H:ℝ)/X*exp 1))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
  have hnx : X ≤ (n:ℝ) := hlo.trans (by exact_mod_cast Nat.succ_le_of_lt h₁)
  have hny : ((n+H:ℕ):ℝ) ≤ 2*X :=
    (Nat.cast_le.mpr (Nat.add_le_add_right h₂ _)).trans hhi
  have hn0 := hx.trans_le hnx
  let a := log ((n:ℝ)/X)
  let b := log (((n+H:ℕ):ℝ)/X)
  have ha : 0 ≤ a := log_nonneg ((one_le_div hx).mpr hnx)
  have hb : b ≤ 1 := by
    have h := log_le_sub_one_of_pos (show 0 < ((n+H:ℕ):ℝ)/X by positivity)
    exact h.trans (by linarith only [(div_le_iff₀ hx).mpr hny])
  have hab : a ≤ b := log_le_log (by positivity)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right n H)) hx.le)
  have hlen : b-a ≤ (H:ℝ)/X := by
    unfold a b
    rw [← log_div (by positivity) (by positivity),div_div_div_cancel_right₀ hx.ne',Nat.cast_add]
    apply (log_le_sub_one_of_pos (by positivity)).trans
    rw [add_div, div_self hn0.ne',add_sub_cancel_left]
    exact div_le_div_of_nonneg_left (by positivity) hx hnx
  have hshift : F (n+H) - F n = ∫ v in a..b, G v :=
    intervalIntegral.integral_Iic_sub_Iic hg.integrableOn hg.integrableOn
  rw [hshift,mul_assoc,← intervalIntegral.integral_const_mul]
  refine (window_integral_sq_le f hf hab (by positivity) hlen).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine intervalIntegral.integral_mono_on hab ((hf.norm.pow 2).intervalIntegrable _ _)
    (hg.const_mul _).intervalIntegrable ?_
  intro t ht
  have ht₀ := ha.trans ht.1
  have ht₁ := ht.2.trans hb
  have hs : 1 ≤ exp 1 * exp (-t^2) := by
    rw [← exp_add]
    exact one_le_exp (by nlinarith)
  unfold G
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) hs

end PrimeShifts
