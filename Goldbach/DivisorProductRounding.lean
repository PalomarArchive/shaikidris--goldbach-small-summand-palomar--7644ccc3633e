module
public import Goldbach.DivisorClassRounding
@[expose] public section

/-!
# Fixed classes and diagonal of a product of divisor weights

Expansion in both divisor variables costs the product of the two
absolute coefficient masses. This applies to the presieve times the
linear sieve in a fixed class, and to the presieve squared on the
whole interval. The diagonal does not need a shifted spectral estimate.
-/

namespace Goldbach
open Finset

noncomputable def divisorClassDensity (d W v : ℕ) : ℝ :=
  if d.gcd W ∣ v then 1 / (d.lcm W : ℝ) else 0

noncomputable def divisorProductDensity (D E W v : ℕ) (a b : ℕ → ℝ) :=
  ∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 E, a d * b e * divisorClassDensity (d.lcm e) W v

private theorem divisorProduct_entry {x Y : ℝ} (hx : 0 ≤ x) (hY : 0 ≤ Y)
    (d e W v : ℕ) (hd : 0 < d) (he : 0 < e) (hW : 0 < W) (a b : ℝ) :
    |(∑ n ∈ (Ioc ⌊x⌋₊ ⌊x+Y⌋₊).filter fun n => n ≡ v [MOD W],
      (if d ∣ n then a else 0) * (if e ∣ n then b else 0)) -
      Y * (a * b * divisorClassDensity (d.lcm e) W v)| ≤ |a| * |b| := by
  let I := Ioc ⌊x⌋₊ ⌊x+Y⌋₊
  have hh (n : ℕ) : (if d ∣ n then a else 0) * (if e ∣ n then b else 0) =
      if d.lcm e ∣ n then a*b else 0 := by
    by_cases hd : d ∣ n <;> by_cases he : e ∣ n <;> simp [Nat.lcm_dvd_iff, hd, he]
  have hf : ((I.filter fun n => n ≡ v [MOD W]).filter fun n => d.lcm e ∣ n) =
      I.filter fun n => d.lcm e ∣ n ∧ n ≡ v [MOD W] := by
    ext n
    simp only [mem_filter]
    tauto
  have hb := divisor_class_rounding hx hY (d.lcm e) W v (Nat.lcm_pos hd he) hW
  have ht : (if (d.lcm e).gcd W ∣ v then Y / ((d.lcm e).lcm W : ℝ) else 0) =
      Y * divisorClassDensity (d.lcm e) W v := by
    unfold divisorClassDensity
    split <;> simp [div_eq_mul_inv]
  rw [ht] at hb
  simp_rw [hh]
  rw [← sum_filter, hf, sum_const, nsmul_eq_mul,
    show Y * (a*b*divisorClassDensity (d.lcm e) W v) =
      Y * divisorClassDensity (d.lcm e) W v * (a*b) by ring,
    ← sub_mul, abs_mul, abs_mul]
  exact mul_le_of_le_one_left (by positivity) hb

theorem divisorProduct_interval_rounding {x Y : ℝ} (hx : 0 ≤ x) (hY : 0 ≤ Y)
    (D E W v : ℕ) (hW : 0 < W) (a b : ℕ → ℝ) :
    |(∑ n ∈ (Ioc ⌊x⌋₊ ⌊x+Y⌋₊).filter fun n => n ≡ v [MOD W],
      roughDivisorSum D a n * roughDivisorSum E b n) -
        Y * divisorProductDensity D E W v a b| ≤
      (∑ d ∈ Icc 1 D, |a d|) * (∑ e ∈ Icc 1 E, |b e|) := by
  unfold roughDivisorSum divisorProductDensity
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  rw [sum_comm, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he =>
    divisorProduct_entry hx hY d e W v (mem_Icc.mp hd).1 (mem_Icc.mp he).1 hW _ _)

theorem presieve_square_interval_rounding {x Y : ℝ} (hx : 0 ≤ x) (hY : 0 ≤ Y)
    (D : ℕ) (a : ℕ → ℝ) (ha : ∀ d ∈ Icc 1 D, |a d| ≤ 1) :
    |(∑ n ∈ Ioc ⌊x⌋₊ ⌊x+Y⌋₊, roughDivisorSum D a n ^ 2) -
      Y * roughPairDensity D 0 a| ≤ (D:ℝ)^2 := by
  have h := divisorProduct_interval_rounding hx hY D D 1 0 (by decide) a a
  have hden : divisorProductDensity D D 1 0 a a = roughPairDensity D 0 a := by
    simp [divisorProductDensity, divisorClassDensity, roughPairDensity, div_eq_mul_inv]
  have hmass : (∑ d ∈ Icc 1 D, |a d|) ≤ (D : ℝ) := by
    exact (sum_le_sum ha).trans (by simp)
  have hm (n : ℕ) : n ≡ 0 [MOD 1] := Nat.modEq_zero_iff_dvd.mpr (one_dvd _)
  simp only [hden, hm, filter_true] at h
  simp only [sq]
  exact h.trans (mul_self_le_mul_self (sum_nonneg fun _ _ => abs_nonneg _) hmass)

end Goldbach
