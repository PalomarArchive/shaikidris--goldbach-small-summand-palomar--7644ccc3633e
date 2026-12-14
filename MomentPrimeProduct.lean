module
public import MomentClassCRT
public import Mathlib.Data.Nat.GCD.BigOperators
@[expose] public section
namespace PrimeShifts
open Finset

theorem unitAllowed_count_modulus_congr {m a b : ℕ} [NeZero a] [NeZero b]
    (h : Fin m → ℤ) (hab : a = b) :
    (unitAllowedZMod h a).card = (unitAllowedZMod h b).card := by
  subst b
  rfl

/-- Counting admissible residues modulo a squarefree product factors into its
local prime counts, even when shifts collide or a factor vanishes. -/
theorem unitAllowed_prime_product {m : ℕ} (h : Fin m → ℤ)
    (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) :
    letI : NeZero (∏ p ∈ s, p) := ⟨by
      apply Finset.prod_ne_zero_iff.mpr
      intro p ph
      exact (hp p ph).ne_zero⟩
    (unitAllowedZMod h (∏ p ∈ s, p)).card =
      ∏ p ∈ s, (p - ((occupiedNonzeroResidues h p).card + 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty]
      have hall : unitAllowedZMod h 1 = Finset.univ := by
        ext x
        simp only [unitAllowedZMod, mem_filter, mem_univ, true_and, iff_true]
        constructor
        · have hx : x = 1 := Subsingleton.elim _ _
          rw [hx]
          exact isUnit_one
        · intro i
          have hx : x + (h i : ZMod 1) = 1 := Subsingleton.elim _ _
          rw [hx]
          exact isUnit_one
      rw [hall, Finset.card_univ, ZMod.card]
  | @insert p s hps ih =>
      have hpp : p.Prime := hp p (by simp)
      have hsp : ∀ q ∈ s, q.Prime := by
        intro q hq
        exact hp q (by simp [hq])
      have hn : (∏ q ∈ s, q) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro q hq
        exact (hsp q hq).ne_zero
      letI : NeZero p := ⟨hpp.ne_zero⟩
      letI : NeZero (∏ q ∈ s, q) := ⟨hn⟩
      have hcop : p.Coprime (∏ q ∈ s, q) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro q hq
        exact (Nat.coprime_primes hpp (hsp q hq)).mpr (by
          intro heq
          exact hps (heq ▸ hq))
      have ht : (unitAllowedZMod h (p * ∏ q ∈ s, q)).card =
          (p - ((occupiedNonzeroResidues h p).card + 1)) *
            ∏ q ∈ s, (q - ((occupiedNonzeroResidues h q).card + 1)) := by
        rw [unitAllowedZMod_card_mul h hcop, ih hsp, unitAllowedZMod_prime h hpp,
          allowedZMod_card, occupiedZMod_card_eq]
      letI : NeZero (∏ q ∈ insert p s, q) := ⟨by
        rw [Finset.prod_insert hps]
        exact mul_ne_zero hpp.ne_zero hn⟩
      convert ht using 1
      · exact unitAllowed_count_modulus_congr h (Finset.prod_insert hps)
      · simp only [Finset.prod_insert hps]

#print axioms unitAllowed_prime_product
end PrimeShifts
