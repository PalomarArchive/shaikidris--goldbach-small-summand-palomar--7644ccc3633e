module
public import PrimeWindowCost
public import ShortIntervalZeroIncrement
public import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Definitions

@[expose] public section

/-! # Pointwise remainder estimates at height X^(2/3) -/

namespace PrimeShifts
open Real
open BombieriVinogradov.SiegelWalfisz

theorem window_explicit_remainders {X : ℝ} (hx : 8 ≤ X) (hl : 1 ≤ log X)
    {m q : ℕ} (hm : X ≤ m) (hm' : (m:ℝ) ≤ 2*X) (hq : 0 < q) (hq' : (q:ℝ) ≤ X) :
    (m:ℝ)/windowHeight X * log m ^ 2 ≤ 8 * windowRemainder X ∧
    explicitFormulaRemainderMajorant q m (windowHeight X) ≤ 22 * windowRemainder X := by
  obtain ⟨h₁,h₂,h₃⟩ := window_endpoint_scales hx hm hm'
  have hp : 0 < X := by linarith
  have hT : 0 < windowHeight X := by unfold windowHeight; positivity
  have hmp := hp.trans_le hm
  have hqm : log ((q*m:ℕ):ℝ) ≤ 3*log X := by
    rw [Nat.cast_mul,log_mul (by positivity) hmp.ne']
    linarith only [log_le_log (by positivity) hq',h₂]
  have hL : 0 < log X := by linarith
  have hU : (m:ℝ)^(1/4:ℝ) * log m ≤ 4 * windowRemainder X := by
    calc
      _ ≤ 2*X^(1/3:ℝ) * (2*log X) := mul_le_mul h₃ h₂ (log_natCast_nonneg _) (by positivity)
      _ ≤ 2*X^(1/3:ℝ) * (2*log X^2) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = _ := by unfold windowRemainder; ring
  constructor
  · exact (mul_le_mul h₁ (pow_le_pow_left₀ (log_natCast_nonneg _) h₂ 2)
      (sq_nonneg _) (by positivity)).trans_eq (by unfold windowRemainder; ring)
  unfold explicitFormulaRemainderMajorant
  exact (add_le_add (mul_le_mul h₁ (pow_le_pow_left₀ (log_natCast_nonneg _) hqm 2)
    (sq_nonneg _) (by positivity)) hU).trans_eq (by unfold windowRemainder; ring)

/-- A possible isolated zero is differenced at the two endpoints before
estimating its contribution. -/
theorem window_isolated_zero {X : ℝ} (hx : 8 ≤ X) (hl : 1 ≤ log X)
    {m H : ℕ} (hm : X ≤ m) (hH : (H:ℝ) ≤ X^(3/4:ℝ))
    {e : Option ℂ} (he : ∀ s, e = some s → s.re = 1/2) :
    ‖exceptionalZeroContribution (m+H) e - exceptionalZeroContribution m e‖ ≤
      windowRemainder X := by
  have hxp : 0 < X := by linarith
  cases e with
  | none =>
    simp only [exceptionalZeroContribution,sub_self,norm_zero]
    unfold windowRemainder
    positivity
  | some s =>
    have hs := he s rfl
    have hn : s ≠ 0 := by intro h; simp [h] at hs
    have hmn : (m:ℝ) ≤ ((m+H:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right m H
    have ht := norm_cpow_div_sub_le_interval (hxp.trans_le hm) hmn s hn (by linarith)
    rw [Complex.ofReal_natCast,Complex.ofReal_natCast,hs,
      show ((m+H:ℕ):ℝ)-(m:ℝ)=(H:ℝ) by rw [Nat.cast_add,add_sub_cancel_left]] at ht
    refine ht.trans ?_
    calc
      _ ≤ X^((1:ℝ)/2-1)*X^(3/4:ℝ) :=
        mul_le_mul (rpow_le_rpow_of_nonpos hxp hm (by norm_num)) hH (by positivity) (by positivity)
      _ = X^(1/4:ℝ) := by rw [← rpow_add hxp]; norm_num
      _ ≤ X^(1/3:ℝ) := rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ ≤ windowRemainder X := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)

theorem window_signed_error_le {a b c d r t : ℂ} {E R : ℝ}
    (ha : ‖a+c+r‖ ≤ E) (hb : ‖b+d+t‖ ≤ E) (hr : ‖r-t‖ ≤ R) :
    ‖a-b‖ ≤ ‖c-d‖ + (2*E+R) := by
  have h := (norm_sub_le (a+c+r) (b+d+t)).trans (add_le_add ha hb)
  have hh := (norm_sub_le ((a+c+r)-(b+d+t)) (r-t)).trans (add_le_add h hr)
  have hhh := norm_sub_le (((a+c+r)-(b+d+t))-(r-t)) (c-d)
  rw [show (a+c+r-(b+d+t)-(r-t)-(c-d)) = a-b by ring] at hhh
  linarith only [hh,hhh]

end PrimeShifts
