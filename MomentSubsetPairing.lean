module
public import MomentTestSymmetry
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
@[expose] public section
namespace PrimeShifts
open Finset

/-- Pair each subset omitting a distinguished shift with the subset formed
by inserting it. This is the exact finite deletion identity for Z. -/
theorem subset_sum_pair_at_shift {α : Type*} [DecidableEq α]
    (J : Finset α) (a : α) (ha : a ∈ J) (D : Finset α → ℝ) :
    (∑ S ∈ J.powerset, D S) =
      ∑ S ∈ (J.erase a).powerset, (D S + D (insert a S)) := by
  have h : a ∉ J.erase a := Finset.notMem_erase a J
  have hJ : insert a (J.erase a) = J := Finset.insert_erase ha
  calc
    _ = ∑ S ∈ (insert a (J.erase a)).powerset, D S := by rw [hJ]
    _ = _ := by rw [Finset.sum_powerset_insert h, ← Finset.sum_add_distrib]

/-- If the two weights in a pair have been replaced by their deleted-variable
representations, the whole original weight equals the reduced-list weight. -/
theorem subset_sum_prime_deletion {α : Type*} [DecidableEq α]
    (J : Finset α) (a : α) (ha : a ∈ J)
    (D E T : Finset α → ℝ)
    (h0 : ∀ S ∈ (J.erase a).powerset, D S = E S)
    (h1 : ∀ S ∈ (J.erase a).powerset, D (insert a S) = T S) :
    (∑ S ∈ J.powerset, D S) =
      ∑ S ∈ (J.erase a).powerset, (E S + T S) := by
  rw [subset_sum_pair_at_shift J a ha D]
  apply sum_congr rfl
  intro S hS
  rw [h0 S hS, h1 S hS]

/-- A prime-event upper bound remains valid after inserting any real
multiplier that is known to equal one on the event. -/
theorem prime_event_square_dominance (Z Zdel G : ℝ) (event : Prop) [Decidable event]
    (heq : event → Z = Zdel) (hG : event → G = 1) :
    (if event then Z^2 else 0) ≤ G^2 * Zdel^2 := by
  classical
  by_cases h : event
  · simp [h,heq h,hG h]
  · simp [h, mul_nonneg (sq_nonneg _) (sq_nonneg _)]

/-- On a prime target above the divisor cutoff, the only admissible
divisor is one. -/
theorem prime_target_small_divisor (p d N : ℕ) (hp : p.Prime)
    (hcut : N < p) (hdN : d ≤ N) (hdp : d ∣ p) : d = 1 := by
  rcases hp.eq_one_or_self_of_dvd d hdp with h | h
  · exact h
  · omega

/-- Thus an arbitrary finite divisor-weight sum at that target collapses
to its divisor-one term, exactly as used in the prime deletion step. -/
theorem prime_target_divisor_sum_collapses (p N : ℕ) (D : Finset ℕ) (A : ℕ → ℝ)
    (hp : p.Prime) (hcut : N < p) (hone : 1 ∈ D)
    (hbound : ∀ d ∈ D, d ≤ N) :
    (∑ d ∈ D.filter (fun d => d ∣ p), A d) = A 1 := by
  have heq : D.filter (fun d => d ∣ p) = {1} := by
    ext d
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hd,hdiv⟩
      exact prime_target_small_divisor p d N hp hcut (hbound d hd) hdiv
    · intro h
      subst d
      simp [hone]
  rw [heq, sum_singleton]

#print axioms prime_target_divisor_sum_collapses
#print axioms prime_target_small_divisor
#print axioms subset_sum_pair_at_shift
#print axioms subset_sum_prime_deletion
#print axioms prime_event_square_dominance
end PrimeShifts
