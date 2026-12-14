module
public import Goldbach.RoughPairPeriod
public import Mathlib.Data.Int.CardIntervalMod
@[expose] public section

/-!
# Rounding congruence counts on the prescribed real interval

The floor at either endpoint does not change the index of the last point
of an integral progression. This leaves an error of at most one, including
for a progression whose first nonnegative point is beyond the interval.
-/

namespace Goldbach
open Finset

private theorem residue_floor_eq {x : ℝ} (hx : 0 ≤ x) (v m : ℕ) (hm : 0 < m) :
    ⌊((⌊x⌋₊ : ℕ) - v) / (m : ℚ)⌋ = ⌊(x - v) / (m : ℝ)⌋ := by
  apply Int.floor_congr
  intro i
  rw [le_div_iff₀ (by positivity : (0 : ℚ) < m), le_div_iff₀ (by positivity : (0 : ℝ) < m),
    le_sub_iff_add_le, le_sub_iff_add_le]
  have h : (i * (m : ℤ) + v ≤ (⌊x⌋₊ : ℤ)) ↔ (↑(i * (m : ℤ) + v) : ℝ) ≤ x := by
    rw [Int.natCast_floor_eq_floor hx, Int.le_floor]
  push_cast at h
  exact_mod_cast h

theorem residue_interval_rounding {x Y : ℝ} (hx : 0 ≤ x) (hY : 0 ≤ Y)
    (v m : ℕ) (hm : 0 < m) :
    |(((Ioc ⌊x⌋₊ ⌊x+Y⌋₊).filter fun n => n ≡ v [MOD m]).card : ℝ) - Y / m| ≤ 1 := by
  have h := Nat.Ioc_filter_modEq_card ⌊x⌋₊ ⌊x+Y⌋₊ hm v
  have hpos : (0:ℝ) < m := by positivity
  have hmo : (x - v) / (m : ℝ) ≤ (x+Y - v) / m :=
    div_le_div_of_nonneg_right (by linarith) hpos.le
  rw [residue_floor_eq (add_nonneg hx hY) v m hm, residue_floor_eq hx v m hm,
    max_eq_left (sub_nonneg.mpr (Int.floor_mono hmo))] at h
  have hc := congrArg (fun z : ℤ => (z : ℝ)) h
  push_cast at hc
  rw [hc]
  have he : Y / m = (x+Y - v) / (m : ℝ) - (x - v) / m := by rw [← sub_div]; ring_nf
  rw [he, abs_le]
  constructor
  · linarith only [Int.floor_le ((x-v)/(m:ℝ)), Int.lt_floor_add_one ((x+Y-v)/(m:ℝ))]
  · linarith only [Int.floor_le ((x+Y-v)/(m:ℝ)), Int.lt_floor_add_one ((x-v)/(m:ℝ))]

/-- A divisor test and a prescribed class cut out one progression
exactly when the gcd divides the class representative. -/
theorem divisor_class_rounding {x Y : ℝ} (hx : 0 ≤ x) (hY : 0 ≤ Y)
    (d W v : ℕ) (hd : 0 < d) (hW : 0 < W) :
    |(((Ioc ⌊x⌋₊ ⌊x+Y⌋₊).filter fun n => d ∣ n ∧ n ≡ v [MOD W]).card : ℝ) -
      (if d.gcd W ∣ v then Y / (d.lcm W : ℝ) else 0)| ≤ 1 := by
  by_cases h : d.gcd W ∣ v
  · have hg := (Nat.modEq_zero_iff_dvd.mpr h).symm
    let z := (Nat.chineseRemainder' hg).val
    have hz : z ≡ 0 [MOD d] := (Nat.chineseRemainder' hg).property.1
    have hv : z ≡ v [MOD W] := (Nat.chineseRemainder' hg).property.2
    have heq : ∀ n, d ∣ n ∧ n ≡ v [MOD W] ↔ n ≡ z [MOD d.lcm W] := by
      intro n
      rw [← Nat.modEq_zero_iff_dvd]
      exact ⟨fun ⟨ha,hb⟩ => Nat.mod_lcm (ha.trans hz.symm) (hb.trans hv.symm),
        fun hn => ⟨(hn.of_dvd (Nat.dvd_lcm_left d W)).trans hz,
          (hn.of_dvd (Nat.dvd_lcm_right d W)).trans hv⟩⟩
    simp_rw [heq, ite_eq_left h]
    exact residue_interval_rounding hx hY z _ (Nat.lcm_pos hd hW)
  have hemp : ((Ioc ⌊x⌋₊ ⌊x+Y⌋₊).filter fun n => d ∣ n ∧ n ≡ v [MOD W]) = ∅ := by
    apply filter_eq_empty_iff.mpr
    rintro n _ ⟨hn,hv⟩
    exact h (Nat.modEq_zero_iff_dvd.mp ((hv.symm.of_dvd (Nat.gcd_dvd_right d W)).trans
      (Nat.modEq_zero_iff_dvd.mpr ((Nat.gcd_dvd_left d W).trans hn))))
  simp [hemp,h]

end Goldbach
