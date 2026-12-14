module
public import Goldbach.SquaredDivisorWeight
public import Goldbach.ConditionedTupleDensity
@[expose] public section

/-! # Exact interval transfer for the divisor-tuple densities -/

namespace Goldbach

open Finset PrimeShifts GoldbachEvenClasses

/-- The complete divisor-tuple density rounds uniformly on a real interval. -/
theorem integerTupleDensity_interval_error {x Y : ℝ} (hx : 0 ≤ x) (hY : 0 ≤ Y)
    {m : ℕ} (h : Fin m → ℤ) (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) :
    |(((Ioc ⌊x⌋₊ ⌊x+Y⌋₊).filter (correlationCompatible h d)).card : ℝ) -
      Y * (integerTupleDensity h d : ℝ)| ≤ 1 := by
  classical
  have hQ : 0 < correlationModulus d := Nat.pos_of_dvd_of_pos (correlation_modulus_dvd_prod d)
    (prod_pos (fun i _ => hd i))
  by_cases hcompat : ∃ a : ℕ, a < correlationModulus d ∧ correlationCompatible h d a
  · obtain ⟨a, ha, hcomp⟩ := hcompat
    have heq (n : ℕ) : correlationCompatible h d n ↔ n ≡ a [MOD correlationModulus d] :=
      ⟨fun hn => compatible_sources_modEq hn hcomp,
        fun hn => (correlationCompatible_modEq h d hn).mpr hcomp⟩
    simp_rw [heq]
    rw [integerTupleDensity, ite_eq_left ⟨a, ha, hcomp⟩]
    push_cast
    simpa only [div_eq_mul_inv, one_mul] using residue_interval_rounding hx hY a _ hQ
  · have hemp : ((Ioc ⌊x⌋₊ ⌊x+Y⌋₊).filter (correlationCompatible h d)) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro n _ hn
      exact hcompat ⟨n % correlationModulus d, Nat.mod_lt _ hQ,
        (correlationCompatible_modEq h d (Nat.mod_modEq _ _)).mpr hn⟩
    rw [hemp, integerTupleDensity, ite_eq_right hcompat]
    norm_num

/-- The correlation of a product of truncated sums uses exactly the
integer-source density in the Fourier calculation. -/
noncomputable def truncatedDivisorTupleDensity {m : ℕ} (h : Fin m → ℤ) (D : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Fintype.piFinset (fun _ : Fin m => Icc 1 D),
    (∏ i, a (d i)) * (integerTupleDensity h d : ℝ)

theorem truncatedDivisorTuple_interval_density_error {x Y : ℝ} (hx : 0 ≤ x) (hY : 0 < Y)
    {m : ℕ} (h : Fin m → ℤ) (D : ℕ) (a : ℕ → ℝ)
    (hstart : ∀ n ∈ Ioc ⌊x⌋₊ ⌊x+Y⌋₊, ∀ i, 0 ≤ (n : ℤ) + h i) :
    |(∑ n ∈ Ioc ⌊x⌋₊ ⌊x+Y⌋₊, ∏ i, roughDivisorSum D a (((n : ℤ) + h i).toNat))/Y -
      truncatedDivisorTupleDensity h D a| ≤ (∑ d ∈ Icc 1 D, |a d|)^m/Y := by
  classical
  let I := Ioc ⌊x⌋₊ ⌊x+Y⌋₊
  let T := Fintype.piFinset (fun _ : Fin m => Icc 1 D)
  let A (d : Fin m → ℕ) := ∏ i, a (d i)
  let count (d : Fin m → ℕ) : ℝ := (I.filter (correlationCompatible h d)).card
  have hn (n : ℕ) (hn : n ∈ I) :
      (∏ i, roughDivisorSum D a (((n : ℤ) + h i).toNat)) =
        ∑ d ∈ T, if correlationCompatible h d n then A d else 0 := by
    simp only [roughDivisorSum, Finset.prod_univ_sum]
    refine sum_congr rfl fun d _ => ?_
    have hdvd (i : Fin m) : d i ∣ ((n : ℤ)+h i).toNat ↔ (d i : ℤ) ∣ (n : ℤ)+h i := by
      rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg (hstart n hn i)]
    simp_rw [hdvd]
    by_cases hc : correlationCompatible h d n
    · rw [ite_eq_left hc]
      exact prod_congr rfl fun i _ => ite_eq_left (hc i)
    · rw [ite_eq_right hc]
      have hh : ∃ i, ¬ (d i : ℤ) ∣ (n : ℤ)+h i := not_forall.mp hc
      obtain ⟨i, hi⟩ := hh
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have hsum : (∑ n ∈ I, ∏ i, roughDivisorSum D a (((n : ℤ)+h i).toNat)) =
      ∑ d ∈ T, A d * count d := by
    rw [sum_congr rfl hn, sum_comm]
    apply sum_congr rfl
    intro d _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hsumAbs : (∑ d ∈ T, ∏ i, |a (d i)|) = (∑ d ∈ Icc 1 D, |a d|)^m := by
    exact (sum_pow' (Icc 1 D) (fun d => |a d|) m).symm
  change |(∑ n ∈ I, ∏ i, roughDivisorSum D a (((n : ℤ)+h i).toNat))/Y -
      ∑ d ∈ T, A d*(integerTupleDensity h d:ℝ)| ≤ _
  have hnormalize : (Y * (∑ d ∈ T, A d*(integerTupleDensity h d:ℝ)))/Y =
      ∑ d ∈ T, A d*(integerTupleDensity h d:ℝ) := by field_simp [hY.ne']
  rw [hsum, ← hnormalize, ← sub_div, abs_div, abs_of_pos hY]
  apply div_le_div_of_nonneg_right _ hY.le
  rw [mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ d ∈ T, |A d * count d - Y * (A d * (integerTupleDensity h d : ℝ))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ T, ∏ i, |a (d i)| := by
      apply sum_le_sum
      intro d hd
      have hpos (i : Fin m) : 0 < d i :=
        zero_lt_one.trans_le (mem_Icc.mp ((Fintype.mem_piFinset.mp hd) i)).1
      rw [show A d * count d - Y * (A d * (integerTupleDensity h d : ℝ)) =
        A d * (count d - Y * (integerTupleDensity h d : ℝ)) by ring, abs_mul, abs_prod]
      exact mul_le_of_le_one_right (by positivity) (integerTupleDensity_interval_error hx hY.le h d hpos)
    _ = _ := hsumAbs

end Goldbach
