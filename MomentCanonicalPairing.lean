module
public import MomentCanonicalOrder
@[expose] public section
namespace PrimeShifts
open Finset

/-- On a large prime target, each pair of canonical-order divisor weights
combines into the smaller weight with the coordinate-one face added. -/
theorem canonical_prime_target_pair {N n p : ℕ} (a : ℤ) (S : Finset ℤ)
    (hnot : a ∉ S) (hp : p.Prime) (hcut : N < p)
    (htarget : (n:ℤ)+a = (p:ℤ))
    (F : (Fin S.card → ℕ) → ℝ) (G : (Fin (S.card+1) → ℕ) → ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin (S.card+1))) (d : Fin (S.card+1) → ℕ),
      G (d ∘ σ) = G d) :
    let hc : (insert a S).card = S.card+1 := Finset.card_insert_of_notMem hnot
    concreteDivisorSum N n (S.orderEmbOfFin rfl) F +
      concreteDivisorSum N n ((insert a S).orderEmbOfFin hc) G =
    concreteDivisorSum N n (S.orderEmbOfFin rfl) (fun d => F d + G (Fin.snoc d 1)) := by
  classical
  dsimp only
  rw [appended_weight_eq_canonical S a hnot N n G hsym]
  have ht : (n:ℤ) + ((Fin.snoc (fun i : Fin S.card => (S.orderEmbOfFin rfl i : ℤ)) a : Fin (S.card+1) → ℤ) (Fin.last S.card)) = (p:ℤ) := by
    simpa using htarget
  have hdel := compatible_prime_target_divisor_deletion
    (Fin.snoc (S.orderEmbOfFin rfl) a) hp hcut ht G
  have hdel' : concreteDivisorSum N n (Fin.snoc (S.orderEmbOfFin rfl) a) G =
      concreteDivisorSum N n (S.orderEmbOfFin rfl) (fun d => G (Fin.snoc d 1)) := by
    simpa [concreteDivisorSum] using hdel
  rw [hdel', concreteDivisorSum_add]

/-- Sum the canonical-order prime-target identity over every subset of the
remaining shift list, retaining the exact bounded divisor sums. -/
theorem canonical_prime_target_pairs_sum {N n p : ℕ} (a : ℤ) (J : Finset ℤ)
    (ha : a ∈ J) (hp : p.Prime) (hcut : N < p)
    (htarget : (n:ℤ)+a = (p:ℤ))
    (F : ∀ j : ℕ, (Fin j → ℕ) → ℝ)
    (G : ∀ j : ℕ, (Fin (j+1) → ℕ) → ℝ)
    (hsym : ∀ j (σ : Equiv.Perm (Fin (j+1))) (d : Fin (j+1) → ℕ),
      G j (d ∘ σ) = G j d) :
    (∑ S ∈ (J.erase a).powerset,
      (if hnot : a ∉ S then
        concreteDivisorSum N n (S.orderEmbOfFin rfl) (F S.card) +
        concreteDivisorSum N n ((insert a S).orderEmbOfFin
          (Finset.card_insert_of_notMem hnot)) (G S.card)
      else 0)) =
      ∑ S ∈ (J.erase a).powerset,
        concreteDivisorSum N n (S.orderEmbOfFin rfl)
          (fun d => F S.card d + G S.card (Fin.snoc d 1)) := by
  classical
  apply Finset.sum_congr rfl
  intro S hS
  have hnot : a ∉ S := by
    intro hm
    exact (Finset.notMem_erase a J) ((Finset.mem_powerset.mp hS) hm)
  simpa only [dif_pos hnot] using canonical_prime_target_pair a S hnot hp hcut htarget (F S.card) (G S.card) (hsym S.card)

#print axioms canonical_prime_target_pair
#print axioms canonical_prime_target_pairs_sum
end PrimeShifts
