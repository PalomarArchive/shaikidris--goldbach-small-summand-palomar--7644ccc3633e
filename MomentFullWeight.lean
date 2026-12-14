module
public import MomentCanonicalPairing
@[expose] public section
namespace PrimeShifts
open Finset

/-- Canonical-order concrete divisor weight for one subset. -/
noncomputable def canonicalConcreteWeight (N n : ℕ)
    (F : ∀ j : ℕ, (Fin j → ℕ) → ℝ) (S : Finset ℤ) : ℝ :=
  concreteDivisorSum N n (S.orderEmbOfFin rfl) (F S.card)

theorem canonicalConcreteWeight_card (N n : ℕ)
    (F : ∀ j : ℕ, (Fin j → ℕ) → ℝ) (S : Finset ℤ) (k : ℕ) (hk : S.card = k) :
    canonicalConcreteWeight N n F S = concreteDivisorSum N n (S.orderEmbOfFin hk) (F k) := by
  subst k
  rfl

/-- The full canonical subset weight obeys the prime-target deletion identity
for any symmetric family of concrete divisor test functions. -/
theorem canonical_full_weight_prime_deletion {N n p : ℕ} (a : ℤ) (J : Finset ℤ)
    (ha : a ∈ J) (hp : p.Prime) (hcut : N < p)
    (htarget : (n:ℤ)+a = (p:ℤ))
    (F : ∀ j : ℕ, (Fin j → ℕ) → ℝ)
    (hsym : ∀ j (σ : Equiv.Perm (Fin j)) (d : Fin j → ℕ),
      F j (d ∘ σ) = F j d) :
    (∑ S ∈ J.powerset, canonicalConcreteWeight N n F S) =
      ∑ S ∈ (J.erase a).powerset,
        concreteDivisorSum N n (S.orderEmbOfFin rfl)
          (fun d => F S.card d + F (S.card+1) (Fin.snoc d 1)) := by
  classical
  rw [subset_sum_pair_at_shift J a ha (canonicalConcreteWeight N n F)]
  apply Finset.sum_congr rfl
  intro S hS
  have hnot : a ∉ S := by
    intro hm
    exact (Finset.notMem_erase a J) ((Finset.mem_powerset.mp hS) hm)
  have hpair := canonical_prime_target_pair a S hnot hp hcut htarget
    (F S.card) (F (S.card+1)) (hsym (S.card+1))
  rw [canonicalConcreteWeight_card N n F (insert a S) (S.card+1)
    (Finset.card_insert_of_notMem hnot)]
  change concreteDivisorSum N n (S.orderEmbOfFin rfl) (F S.card) + _ = _
  exact hpair

#print axioms canonical_full_weight_prime_deletion
end PrimeShifts
