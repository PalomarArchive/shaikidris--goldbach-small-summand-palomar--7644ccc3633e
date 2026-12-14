module
public import MomentPermutation
@[expose] public section
namespace PrimeShifts
open Finset

/-- A sufficiently large prime target can be deleted at any coordinate,
using the exact concrete compatible Möbius-weighted divisor sum. -/
theorem compatible_prime_target_delete_any {m N p n : ℕ}
    (h : Fin (m+1) → ℤ) (i : Fin (m+1)) (hp : p.Prime) (hcut : N < p)
    (htarget : (n:ℤ) + h i = (p:ℤ)) (A : (Fin (m+1) → ℕ) → ℝ) :
    let σ : Equiv.Perm (Fin (m+1)) := Equiv.swap (Fin.last m) i
    (∑ d ∈ (boundedCorrelationTuples (m+1) N).filter (correlationCompatible h · n),
      divisorCoefficient A d) =
    ∑ d ∈ (boundedCorrelationTuples m N).filter
      (correlationCompatible (Fin.init (h ∘ σ)) · n),
      divisorCoefficient (fun e => A ((Fin.snoc e 1) ∘ σ.symm)) d := by
  classical
  let σ : Equiv.Perm (Fin (m+1)) := Equiv.swap (Fin.last m) i
  have ht : (n:ℤ) + (h ∘ σ) (Fin.last m) = (p:ℤ) := by
    simpa [σ, Function.comp_def] using htarget
  have hperm := compatible_divisor_sum_perm (N := N) σ h n A
  have hdel := compatible_prime_target_divisor_deletion (h ∘ σ) hp hcut ht
    (fun e => A (e ∘ σ.symm))
  exact hperm.symm.trans hdel

#print axioms compatible_prime_target_delete_any
end PrimeShifts
