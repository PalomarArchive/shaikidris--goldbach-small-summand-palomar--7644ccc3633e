module
public import SmallRadiusOneShiftCRT
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- At an odd prime, multiplying the one-shift survival probability by
the local W/φ(W) factor is bounded by the manuscript's local shift weight. -/
theorem one_shift_local_weight_bound (p : ℝ) (hp : 3 ≤ p) (divides : Prop) [Decidable divides] :
    0 ≤ (if divides then p/(p-1) else p*(p-2)/(p-1)^2) ∧
    (if divides then p/(p-1) else p*(p-2)/(p-1)^2) ≤
      (if divides then (p-1)/(p-2) else 1) := by
  have h1 : 0 < p-1 := by linarith
  have h2 : 0 < p-2 := by linarith
  by_cases hd : divides
  · simp only [if_pos hd]
    constructor
    · positivity
    · apply (div_le_div_iff₀ h1 h2).2
      nlinarith
  · simp only [if_neg hd]
    constructor
    · positivity
    · apply (div_le_one (pow_pos h1 2)).2
      nlinarith [sq_nonneg (p-1)]

/-- The prime two contributes zero for an odd shift and two for an even
shift after multiplying by the local W/φ(W) factor. -/
theorem one_shift_two_local (divides : Prop) [Decidable divides] :
    (2:ℝ) * (if divides then 1 else 0) = if divides then 2 else 0 := by
  split <;> simp_all

/-- The abstract local bound is exactly the normalized CRT factor at an
odd prime. -/
theorem normalized_one_shift_factor_odd (p : ℕ) (a : ℤ) (hp : p.Prime) (hodd : 2 < p) :
    ((p:ℝ)/((p-1:ℕ):ℝ)) *
      (((p - ((if a % (p:ℤ) = 0 then 0 else 1) + 1):ℕ):ℝ)/((p-1:ℕ):ℝ)) =
    if a % (p:ℤ) = 0 then (p:ℝ)/((p:ℝ)-1)
    else (p:ℝ)*((p:ℝ)-2)/((p:ℝ)-1)^2 := by
  have hp1 : 1 ≤ p := by omega
  have hp2 : 2 ≤ p := by omega
  have hcast1 : ((p-1:ℕ):ℝ) = (p:ℝ)-1 := by rw [Nat.cast_sub hp1]; norm_num
  have hcast2 : ((p-2:ℕ):ℝ) = (p:ℝ)-2 := by rw [Nat.cast_sub hp2]; norm_num
  have hp3 : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  have hn : (p:ℝ)-1 ≠ 0 := by linarith
  by_cases h : a % (p:ℤ) = 0
  · simp only [if_pos h, zero_add]
    rw [hcast1]
    field_simp [hn]
  · simp only [if_neg h, one_add_one_eq_two]
    rw [hcast1,hcast2]
    field_simp [hn]
    <;> ring

/-- The normalized CRT factor at two is zero or two according to parity. -/
theorem normalized_one_shift_factor_two (a : ℤ) :
    ((2:ℝ)/((2-1:ℕ):ℝ)) *
      (((2 - ((if a % (2:ℤ) = 0 then 0 else 1) + 1):ℕ):ℝ)/((2-1:ℕ):ℝ)) =
      if a % (2:ℤ) = 0 then 2 else 0 := by
  by_cases h : a % (2:ℤ) = 0 <;> simp [h]

#print axioms normalized_one_shift_factor_two
#print axioms normalized_one_shift_factor_odd
#print axioms one_shift_local_weight_bound
#print axioms one_shift_two_local
end PrimeShifts
