module
public import MomentClassPrimeProduct
@[expose] public section
namespace PrimeShifts
open Finset

/-- Totient of a product of distinct primes, with no positivity side conditions
beyond primality. -/
theorem totient_product_distinct_primes (s : Finset ℕ)
    (hp : ∀ p ∈ s, p.Prime) :
    Nat.totient (∏ p ∈ s, p) = ∏ p ∈ s, (p-1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
      have hpp : p.Prime := hp p (by simp)
      have hsp : ∀ q ∈ s, q.Prime := by
        intro q hq
        exact hp q (by simp [hq])
      have hcop : p.Coprime (∏ q ∈ s, q) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro q hq
        exact (Nat.coprime_primes hpp (hsp q hq)).mpr (by
          intro heq
          exact hps (heq ▸ hq))
      simp only [Finset.prod_insert hps, Nat.totient_mul hcop, Nat.totient_prime hpp, ih hsp]

/-- The exact probability that all shifted classes are reduced is the
product of their prime-local conditional probabilities. -/
theorem reducedClass_prime_product_probability {m : ℕ} (h : Fin m → ℤ)
    (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) :
    let W := ∏ p ∈ s, p
    (((reducedShiftClasses W).filter
      (fun x => ∀ i, shiftGoodInClass W x (h i))).card : ℝ) / (W.totient : ℝ) =
      ∏ p ∈ s, ((p - ((occupiedNonzeroResidues h p).card + 1) : ℕ) : ℝ) / ((p-1 : ℕ) : ℝ) := by
  classical
  dsimp only
  rw [reducedClass_prime_product h s hp, totient_product_distinct_primes s hp]
  simp only [Nat.cast_prod]
  rw [Finset.prod_div_distrib]

#print axioms totient_product_distinct_primes
#print axioms reducedClass_prime_product_probability
end PrimeShifts
