module
public import Goldbach.IntegerGoodConvergence
public import Goldbach.IntegerProductVariation
public import EulerSingularTail
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter PrimeShifts
open scoped Topology

/-- Integer-source normalized local factor at zero frequency, extended by
one at nonprimes. -/
noncomputable def integerSingularPrimeFactor (m : ℕ) (h : Fin m → ℤ) (p : ℕ) : ℂ :=
  integerPrimorialQuotientFactor m h (fun _ => 0) ∅ p

/-- Zero-frequency deviations are summable: outside the finite
discriminant-prime set they equal the good-prime deviations. -/
theorem integerSingularPrimeFactor_summable_deviation (m : ℕ) (h : Fin m → ℤ)
    (hshift : ∀ i, h i ≠ 0) :
    Summable (fun p : ℕ => ‖integerSingularPrimeFactor m h p - 1‖) := by
  classical
  have hgood := integerGoodPrimeFactor_summable_deviation m h (fun _ => 0) hshift (by simp)
  apply hgood.congr_cofinite
  filter_upwards [((paperDiscriminant h).natAbs.primeFactors).finite_toSet.compl_mem_cofinite] with p hp
  have hpnot : p ∉ (paperDiscriminant h).natAbs.primeFactors := hp
  by_cases hprime : p.Prime
  · have hnotdiv : ¬ (p:ℤ) ∣ paperDiscriminant h := by
      intro hd
      exact hpnot ((mem_paperExceptionalPrimes_iff h p).mpr ⟨hprime,hd⟩)
    simp [integerGoodPrimeFactor, integerSingularPrimeFactor,
      integerPrimorialQuotientFactor, hprime, hnotdiv]
  · simp [integerGoodPrimeFactor, integerSingularPrimeFactor,
      integerPrimorialQuotientFactor, hprime]

#print axioms integerSingularPrimeFactor_summable_deviation
end GoldbachEvenClasses
