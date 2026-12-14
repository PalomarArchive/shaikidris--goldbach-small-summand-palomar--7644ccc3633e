module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # An elementary summable fourth-power bound for reciprocal totients -/

namespace Goldbach
open Finset

/-- Only 2 and 3 can cost a factor. This deliberately loose absolute
constant avoids using a Mertens estimate in the rational-arc tail. -/
theorem totient_fourth_dominates_cube (q : ℕ) :
    q^3 ≤ 27^4 * q.totient^4 := by
  let S := q.primeFactors
  let d := q / ∏ p ∈ S, p
  have hq : d * ∏ p ∈ S, p = q := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd q)
  have hd : d^3 ≤ d^4 := by
    by_cases h : d = 0
    · simp [h]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (by norm_num)
  have hp (p : ℕ) (h : p ∈ S) : p^3 ≤ (if p < 4 then 27 else 1) * (p-1)^4 := by
    split
    · have hh := (Nat.prime_of_mem_primeFactors h).two_le
      have he : p = 2 ∨ p = 3 := by omega
      rcases he with rfl|rfl <;> norm_num
    · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ p)
      rw [hu,show 4+u-1 = 3+u by omega]
      ring_nf
      omega
  have hc : ∏ p ∈ S, (if p < 4 then 27 else 1 : ℕ) ≤ 27^4 := by
    have hsub : S.filter (· < 4) ⊆ range 4 := fun p h => mem_range.mpr (mem_filter.mp h).2
    rw [← prod_filter,prod_const]
    exact Nat.pow_le_pow_right (by norm_num) ((card_le_card hsub).trans (le_of_eq (card_range 4)))
  calc
    q^3 = (d * ∏ p ∈ S, p)^3 := by rw [hq]
    _ = d^3 * ∏ p ∈ S, p^3 := by rw [mul_pow,prod_pow]
    _ ≤ d^4 * ∏ p ∈ S, (if p < 4 then 27 else 1) * (p-1)^4 :=
      Nat.mul_le_mul hd (prod_le_prod hp)
    _ ≤ d^4 * (27^4 * (∏ p ∈ S, (p-1))^4) := by
      rw [prod_mul_distrib,prod_pow]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
    _ = _ := by rw [Nat.totient_eq_div_primeFactors_mul]; unfold d S; ring

end Goldbach
