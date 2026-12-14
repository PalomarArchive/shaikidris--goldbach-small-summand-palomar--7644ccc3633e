module
public import Goldbach.DivisorClassRounding
@[expose] public section

/-! # Exact shifted-divisor discrepancies on real-endpoint intervals -/

namespace Goldbach

open Finset

/-- The two shifted divisibility tests on the actual integer block `(x,x+Y]`. -/
noncomputable def divisorShiftIntervalCount (x Y : ℝ) (d e k : ℕ) : ℕ :=
  ((Ioc ⌊x⌋₊ ⌊x+Y⌋₊).filter fun n => d ∣ n ∧ e ∣ n+k).card

/-- The contribution remaining after the complete-period density is removed. -/
noncomputable def divisorShiftIntervalError (x Y : ℝ) (d e k : ℕ) : ℝ :=
  (divisorShiftIntervalCount x Y d e k : ℝ) -
    if d.gcd e ∣ k then Y/(d.lcm e:ℝ) else 0

/-- Each compatible shifted pair of divisibility tests has rounding
error at most one. Incompatible tests have zero count and zero density. -/
theorem divisorShiftIntervalError_abs_le_one {x Y : ℝ} (hx : 0 ≤ x) (hY : 0 ≤ Y)
    (d e k : ℕ) (hd : 0 < d) (he : 0 < e) :
    |divisorShiftIntervalError x Y d e k| ≤ 1 := by
  let v := (e-1)*k
  have hvk : v+k = e*k := by
    dsimp [v]
    rw [← Nat.succ_mul, show (e-1).succ = e by omega]
  have hv : v+k ≡ 0 [MOD e] := by
    rw [hvk]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have hshift (n : ℕ) : e ∣ n+k ↔ n ≡ v [MOD e] := by
    rw [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => Nat.ModEq.add_right_cancel' k (h.trans hv.symm),
      fun h => (h.add_right k).trans hv⟩
  have hgd : d.gcd e ∣ v+k := (Nat.gcd_dvd_right d e).trans (Nat.modEq_zero_iff_dvd.mp hv)
  have hgcd : d.gcd e ∣ v ↔ d.gcd e ∣ k :=
    ⟨fun h => (Nat.dvd_add_iff_right h).mpr hgd,
      fun h => (Nat.dvd_add_iff_left h).mpr hgd⟩
  unfold divisorShiftIntervalError divisorShiftIntervalCount
  simp_rw [hshift, ← hgcd]
  exact divisor_class_rounding hx hY d e v hd he

/-- The weighted arithmetic residual of a rough divisor pair on the
literal interval, before any spectral or absolute-value estimate. -/
noncomputable def roughPairIntervalResidual (x Y : ℝ) (D k : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D, c d*c e*divisorShiftIntervalError x Y d e k

/-- The interval pair sum is exactly the complete-period density plus
the weighted sum of shifted congruence discrepancies. -/
theorem roughDivisorSum_interval_pair_residual (x Y : ℝ) (D k : ℕ) (c : ℕ → ℝ) :
    (∑ n ∈ Ioc ⌊x⌋₊ ⌊x+Y⌋₊, roughDivisorSum D c n * roughDivisorSum D c (n+k)) -
      Y * roughPairDensity D k c = roughPairIntervalResidual x Y D k c := by
  have hs :
      (∑ n ∈ Ioc ⌊x⌋₊ ⌊x+Y⌋₊, roughDivisorSum D c n * roughDivisorSum D c (n+k)) =
        ∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D, c d*c e*(divisorShiftIntervalCount x Y d e k : ℝ) := by
    unfold roughDivisorSum
    simp_rw [sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    have ht (n : ℕ) :
        (if d ∣ n then c d else 0) * (if e ∣ n+k then c e else 0) =
          if d ∣ n ∧ e ∣ n+k then c d*c e else 0 := by
      by_cases hn : d ∣ n <;> by_cases hk : e ∣ n+k <;> simp [hn,hk]
    simp_rw [ht]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_comm _ _
  rw [hs]
  unfold roughPairIntervalResidual roughPairDensity
  simp_rw [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  unfold divisorShiftIntervalError
  by_cases h : d.gcd e ∣ k <;> simp only [h,ite_true,ite_false] <;> ring

/-- Applying absolute rounding term by term costs the square of the
absolute divisor coefficient mass. -/
theorem roughPairIntervalResidual_abs_le {x Y : ℝ} (hx : 0 ≤ x) (hY : 0 ≤ Y)
    (D k : ℕ) (c : ℕ → ℝ) :
    |roughPairIntervalResidual x Y D k c| ≤ (∑ d ∈ Icc 1 D, |c d|)^2 := by
  unfold roughPairIntervalResidual
  rw [pow_two,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
  rw [abs_mul,abs_mul]
  exact mul_le_of_le_one_right (by positivity)
    (divisorShiftIntervalError_abs_le_one hx hY d e k (mem_Icc.mp hd).1 (mem_Icc.mp he).1)

/-- On a prescribed real block the deviation of the normalized pair mean
from the full-period mean has the same explicit rounding bound. -/
theorem roughDivisorSum_interval_pair_complete_bound {x Y : ℝ} (hx : 0 ≤ x) (hY : 0 < Y)
    (D Q k : ℕ) (c : ℕ → ℝ) (hQ : 0 < Q)
    (hper : ∀ d ∈ Icc 1 D, c d ≠ 0 → d ∣ Q) :
    |(∑ n ∈ Ioc ⌊x⌋₊ ⌊x+Y⌋₊, roughDivisorSum D c n * roughDivisorSum D c (n+k)) / Y -
      (∑ n ∈ range Q, roughDivisorSum D c n * roughDivisorSum D c (n+k)) / (Q:ℝ)| ≤
      (∑ d ∈ Icc 1 D, |c d|)^2/Y := by
  rw [roughDivisorSum_pair_mean D Q k c hQ hper]
  have hd : Y * roughPairDensity D k c / Y = roughPairDensity D k c := by
    rw [mul_comm,mul_div_cancel_right₀ _ hY.ne']
  rw [← hd,← sub_div,roughDivisorSum_interval_pair_residual,abs_div,abs_of_pos hY]
  exact div_le_div_of_nonneg_right (roughPairIntervalResidual_abs_le hx hY.le D k c) hY.le

/-- The precise residual for transfer from the complete pair mean to
the normalized pair mean on a prescribed block. -/
theorem normalized_roughDivisorSum_interval_pair_residual {x Y R : ℝ} (hY : 0 < Y)
    (D Q k : ℕ) (c : ℕ → ℝ) (hQ : 0 < Q)
    (hper : ∀ d ∈ Icc 1 D, c d ≠ 0 → d ∣ Q) :
    (∑ n ∈ Ioc ⌊x⌋₊ ⌊x+Y⌋₊, (R * roughDivisorSum D c n) *
      (R * roughDivisorSum D c (n+k))) / Y -
    (∑ n ∈ range Q, (R * roughDivisorSum D c n) *
      (R * roughDivisorSum D c (n+k))) / (Q:ℝ) =
      R^2 / Y * roughPairIntervalResidual x Y D k c := by
  have hscale (n : ℕ) :
      (R * roughDivisorSum D c n) * (R * roughDivisorSum D c (n+k)) =
        R^2 * (roughDivisorSum D c n * roughDivisorSum D c (n+k)) := by ring
  simp_rw [hscale, ← mul_sum, mul_div_assoc]
  rw [roughDivisorSum_pair_mean D Q k c hQ hper, ← roughDivisorSum_interval_pair_residual]
  field_simp [hY.ne'] <;> ring

end Goldbach
