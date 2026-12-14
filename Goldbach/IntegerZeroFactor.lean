module
public import Goldbach.IntegerProductVariation
public import EulerZeroComparison
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- At every retained prime, the zero-frequency integer-source quotient
counts all occupied residue classes, including residue zero. -/
theorem integerPrimorialQuotient_zero_retained (m : ℕ) (h : Fin m → ℤ)
    (S : Finset ℕ) (p : ℕ) (hp : p.Prime) (hpS : p ∉ S) :
    integerPrimorialQuotientFactor m h (fun _ => 0) S p =
      (1 - ((shiftValues (fun i => h i % (p:ℤ))).card:ℂ)/(p:ℂ)) /
        (1 - 1/(p:ℂ))^(shiftValues h).card := by
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  simp only [integerPrimorialQuotientFactor, hp, ↓reduceIte, hpS,
    integer_source_factor_zero, paperComparisonFactor_zero m h p hp2, Complex.ofReal_natCast]

/-- Conditioning primes contribute exactly the inverse comparison factor. -/
theorem integerPrimorialQuotient_zero_excluded (m : ℕ) (h : Fin m → ℤ)
    (S : Finset ℕ) (p : ℕ) (hp : p.Prime) (hpS : p ∈ S) :
    integerPrimorialQuotientFactor m h (fun _ => 0) S p =
      ((1 - 1/(p:ℂ))^(shiftValues h).card)⁻¹ := by
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  simp only [integerPrimorialQuotientFactor, hp, ↓reduceIte, hpS,
    paperComparisonFactor_zero m h p hp2, Complex.ofReal_natCast]

#print axioms integerPrimorialQuotient_zero_retained
#print axioms integerPrimorialQuotient_zero_excluded
end GoldbachEvenClasses
