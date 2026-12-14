module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # The cost of shifting from the selected rational to the grid frequency -/

namespace Goldbach
open Filter Real
open scoped Topology

theorem drift_cost_power {H Q T δ : ℝ} (hH : 1 ≤ H) (hQ : 1 ≤ Q)
    (hq : Q ≤ H^(3/4:ℝ)) (ht : H^(3/4:ℝ) ≤ T)
    (hd : |δ| ≤ 1/(T*Q)) :
    √(Q*H) * (1 + H*|2*π*δ|) ≤ (1+2*π)*H^(7/8:ℝ) := by
  have hh := zero_lt_one.trans_le hH
  have hq₀ := zero_lt_one.trans_le hQ
  have ht₀ := hq₀.trans_le (hq.trans ht)
  have ha : √(Q*H) ≤ H^(7/8:ℝ) := calc
    _ ≤ √(H^(3/4:ℝ)*H) := sqrt_le_sqrt (by gcongr)
    _ = H^(7/8:ℝ) := by
      rw [← rpow_add_one hh.ne',sqrt_eq_rpow,← rpow_mul hh.le]
      norm_num
  have hb : √(Q*H) ≤ Q*√H := by
    rw [sqrt_mul hq₀.le]
    have h : √Q ≤ Q := by
      rw [sqrt_eq_rpow]
      exact rpow_le_self_of_one_le hQ (by norm_num)
    exact mul_le_mul_of_nonneg_right h (sqrt_nonneg _)
  have hc : √(Q*H) * H * |δ| ≤ H^(7/8:ℝ) := calc
    _ ≤ Q*√H * H * (1/(T*Q)) := by gcongr
    _ = (√H * H) / T := by field_simp
    _ ≤ H^(3/4:ℝ) := by
      rw [div_le_iff₀ ht₀]
      refine le_trans (b := H^(3/4:ℝ)*H^(3/4:ℝ)) ?_ (by gcongr)
      rw [sqrt_eq_rpow,← rpow_add_one hh.ne',← rpow_add hh]
      norm_num
    _ ≤ H^(7/8:ℝ) := rpow_le_rpow_of_exponent_le hH (by norm_num)
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*π)]
  calc
    _ = √(Q*H) + 2*π*(√(Q*H) * H * |δ|) := by ring
    _ ≤ H^(7/8:ℝ) + 2*π*H^(7/8:ℝ) := by gcongr
    _ = _ := by ring

theorem drift_cost_absorb {D : ℝ} (hd : 0 < D) :
    ∀ᶠ H : ℝ in atTop, ∀ Q T δ : ℝ, 1 ≤ Q → Q ≤ H^(3/4:ℝ) →
      H^(3/4:ℝ) ≤ T → |δ| ≤ 1/(T*Q) →
      D * √(Q*H) * (1+log H)^2 * (1+H*|2*π*δ|) ≤ H / (log H)^2 := by
  have hu : Tendsto (fun H : ℝ => (log H)^4 / H^(1/8:ℝ)) atTop (𝓝 0) := by
    simpa only [rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop ((4:ℕ):ℝ) (by norm_num : (0:ℝ)<1/8)).tendsto_div_nhds_zero
  have hv := hu.const_mul (4*D*(1+2*π))
  rw [mul_zero] at hv
  filter_upwards [eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop 1,
    hv.eventually (gt_mem_nhds zero_lt_one)] with H hH hl he
  intro Q T δ hQ hq ht hδ
  have hh := zero_lt_one.trans_le hH
  have hl₀ := zero_lt_one.trans_le hl
  change 4*D*(1+2*π)*((log H)^4/H^(1/8:ℝ)) < 1 at he
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at he
  have hs : (1+log H)^2 ≤ (2*log H)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have ha := drift_cost_power hH hQ hq ht hδ
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = D * (√(Q*H) * (1+H*|2*π*δ|)) * (1+log H)^2 * (log H)^2 := by ring
    _ ≤ D * ((1+2*π)*H^(7/8:ℝ)) * (2*log H)^2 * (log H)^2 := by gcongr
    _ = 4*D*(1+2*π)*(log H)^4 * H^(7/8:ℝ) := by ring
    _ ≤ H^(1/8:ℝ) * H^(7/8:ℝ) := mul_le_mul_of_nonneg_right he.le (by positivity)
    _ = H := by rw [← rpow_add hh]; norm_num

end Goldbach
