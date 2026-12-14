module
public import MomentArbitraryDeletion
public import Mathlib.Data.Finset.Sort
@[expose] public section
namespace PrimeShifts
open Finset

/-- The actual truncated compatible Möbius-weighted divisor sum. -/
noncomputable def concreteDivisorSum {m : ℕ} (N n : ℕ)
    (h : Fin m → ℤ) (A : (Fin m → ℕ) → ℝ) : ℝ :=
  ∑ d ∈ (boundedCorrelationTuples m N).filter (correlationCompatible h · n),
    divisorCoefficient A d

theorem concreteDivisorSum_add {m : ℕ} (N n : ℕ)
    (h : Fin m → ℤ) (A B : (Fin m → ℕ) → ℝ) :
    concreteDivisorSum N n h A + concreteDivisorSum N n h B =
      concreteDivisorSum N n h (fun d => A d + B d) := by
  unfold concreteDivisorSum divisorCoefficient
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  ring

/-- The contribution with the distinguished shift appended last. -/
noncomputable def appendedConcreteWeight (a : ℤ) (N n : ℕ)
    (G : ∀ j : ℕ, (Fin (j+1) → ℕ) → ℝ) (T : Finset ℤ) : ℝ :=
  concreteDivisorSum N n (Fin.snoc (T.orderEmbOfFin rfl) a) (G T.card)

/-- A paired representation, with other shifts in increasing order. -/
noncomputable def pairedConcreteWeight (a : ℤ) (N n : ℕ)
    (F : ∀ j : ℕ, (Fin j → ℕ) → ℝ)
    (G : ∀ j : ℕ, (Fin (j+1) → ℕ) → ℝ)
    (S : Finset ℤ) : ℝ :=
  if a ∈ S then appendedConcreteWeight a N n G (S.erase a)
  else concreteDivisorSum N n (S.orderEmbOfFin rfl) (F S.card)

/-- On a sufficiently large prime target, pairing the actual divisor weights
for subsets omitting and containing that target produces the divisor sum
whose test is F plus the coordinate-one face of G. -/
theorem paired_concrete_prime_target {N n p : ℕ} (a : ℤ) (J : Finset ℤ)
    (ha : a ∈ J) (hp : p.Prime) (hcut : N < p)
    (htarget : (n:ℤ)+a = (p:ℤ))
    (F : ∀ j : ℕ, (Fin j → ℕ) → ℝ)
    (G : ∀ j : ℕ, (Fin (j+1) → ℕ) → ℝ) :
    (∑ S ∈ J.powerset, pairedConcreteWeight a N n F G S) =
      ∑ S ∈ (J.erase a).powerset,
        concreteDivisorSum N n (S.orderEmbOfFin rfl)
          (fun d => F S.card d + G S.card (Fin.snoc d 1)) := by
  classical
  rw [subset_sum_pair_at_shift J a ha (pairedConcreteWeight a N n F G)]
  apply Finset.sum_congr rfl
  intro S hS
  have hnot : a ∉ S := by
    have hsub := Finset.mem_powerset.mp hS
    intro hin
    exact (Finset.notMem_erase a J) (hsub hin)
  have hs : (insert a S).erase a = S := Finset.erase_insert hnot
  simp only [pairedConcreteWeight, hnot, ↓reduceIte, Finset.mem_insert_self, hs]
  unfold appendedConcreteWeight
  have ht : (n:ℤ) + ((Fin.snoc (fun i : Fin S.card => (S.orderEmbOfFin rfl i : ℤ)) a : Fin (S.card+1) → ℤ) (Fin.last S.card)) = (p:ℤ) := by
    simpa using htarget
  have hdel := compatible_prime_target_divisor_deletion
    (Fin.snoc (S.orderEmbOfFin rfl) a) hp hcut ht (G S.card)
  have hdel' : concreteDivisorSum N n (Fin.snoc (S.orderEmbOfFin rfl) a) (G S.card) =
      concreteDivisorSum N n (S.orderEmbOfFin rfl) (fun d => G S.card (Fin.snoc d 1)) := by
    simpa [concreteDivisorSum] using hdel
  rw [hdel', concreteDivisorSum_add]

#print axioms concreteDivisorSum_add
#print axioms paired_concrete_prime_target
end PrimeShifts
