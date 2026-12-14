module
public import MomentTail
@[expose] public section
namespace PrimeShifts
open Finset

/-- The binomial factor inequality underlying the uniform list recurrence. -/
theorem choose_successor_weight_le (t j : ℕ) :
    (j+1) * Nat.choose t (j+1) ≤ t * Nat.choose t j := by
  calc
    _ = Nat.choose t j * (t-j) := by
      rw [Nat.mul_comm, Nat.choose_succ_right_eq]
    _ ≤ Nat.choose t j * t := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = _ := Nat.mul_comm _ _

/-- Coefficients formed from any nonnegative weights on classes with at most
k surviving shifts satisfy the manuscript recurrence (A.2). -/
theorem moment_coefficient_recurrence {ι : Type*} (S : Finset ι)
    (weight : ι → ℝ) (count : ι → ℕ) (k j : ℕ) (b : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ weight i) (hb : 0 ≤ b)
    (hk : ∀ i ∈ S, count i ≤ k) :
    ((j+1:ℕ):ℝ) * (b^(j+1) * ∑ i ∈ S, weight i * (Nat.choose (count i) (j+1) : ℝ)) ≤
      ((k:ℝ)*b) * (b^j * ∑ i ∈ S, weight i * (Nat.choose (count i) j : ℝ)) := by
  have hsum : ((j+1:ℕ):ℝ) * (∑ i ∈ S, weight i * (Nat.choose (count i) (j+1) : ℝ)) ≤
      (k:ℝ) * ∑ i ∈ S, weight i * (Nat.choose (count i) j : ℝ) := by
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro i hi
    have hchoose : (((j+1)*Nat.choose (count i) (j+1):ℕ):ℝ) ≤
        ((count i * Nat.choose (count i) j : ℕ):ℝ) := by
      exact_mod_cast choose_successor_weight_le (count i) j
    have hcount : ((count i:ℝ) * Nat.choose (count i) j) ≤
        (k:ℝ) * Nat.choose (count i) j := by
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast hk i hi
      · positivity
    push_cast at hchoose
    have hh := mul_le_mul_of_nonneg_left (hchoose.trans hcount) (hw i hi)
    convert hh using 1 <;> push_cast <;> ring
  have hp : 0 ≤ b^(j+1) := pow_nonneg hb _
  have hh := mul_le_mul_of_nonneg_left hsum hp
  calc
    _ = b^(j+1) * (((j+1:ℕ):ℝ) * ∑ i ∈ S, weight i * (Nat.choose (count i) (j+1) : ℝ)) := by ring
    _ ≤ b^(j+1) * ((k:ℝ) * ∑ i ∈ S, weight i * (Nat.choose (count i) j : ℝ)) := hh
    _ = _ := by rw [pow_succ]; ring

#print axioms choose_successor_weight_le
#print axioms moment_coefficient_recurrence
end PrimeShifts
