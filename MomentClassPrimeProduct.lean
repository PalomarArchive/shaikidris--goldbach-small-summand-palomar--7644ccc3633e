module
public import MomentPrimeProduct
@[expose] public section
namespace PrimeShifts
open Finset

/-- The reduced classes satisfying all signed-shift conditions factor over
any finite set of primes; repeated shift residues and zero factors are retained. -/
theorem reducedClass_prime_product {m : ℕ} (h : Fin m → ℤ)
    (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) :
    letI : NeZero (∏ p ∈ s, p) := ⟨by
      apply Finset.prod_ne_zero_iff.mpr
      intro p ph
      exact (hp p ph).ne_zero⟩
    ((reducedShiftClasses (∏ p ∈ s, p)).filter
      (fun x => ∀ i, shiftGoodInClass (∏ p ∈ s, p) x (h i))).card =
      ∏ p ∈ s, (p - ((occupiedNonzeroResidues h p).card + 1)) := by
  classical
  letI : NeZero (∏ p ∈ s, p) := ⟨by
    apply Finset.prod_ne_zero_iff.mpr
    intro p ph
    exact (hp p ph).ne_zero⟩
  rw [reducedClass_card_eq_unitAllowed, unitAllowed_prime_product h s hp]

#print axioms reducedClass_prime_product
end PrimeShifts
