module
public import Goldbach.IntegerPrimorialGlobal
public import Goldbach.IntegerPrimorialSeries
public import EulerPrimorialOverride
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter PrimeShifts
open scoped Topology

/-- The conditioned integer quotient has summable deviations by comparison
with the good-prime quotient outside a finite exceptional set. -/
theorem integerPrimorialQuotient_summable_deviation (m : ℕ) (h : Fin m → ℤ)
    (s : Fin m → ℂ) (S : Finset ℕ) (hshift : ∀ i, h i ≠ 0)
    (hs : ∀ i, 0 ≤ (s i).re) :
    Summable (fun p : ℕ => ‖integerPrimorialQuotientFactor m h s S p - 1‖) := by
  classical
  let Q := (paperDiscriminant h).natAbs.primeFactors ∪ S
  have hgood := integerGoodPrimeFactor_summable_deviation m h s hshift hs
  apply hgood.congr_cofinite
  filter_upwards [Q.finite_toSet.compl_mem_cofinite] with p hp
  have hpQ : p ∉ Q := hp
  have hpS : p ∉ S := fun hpS => hpQ (Finset.mem_union_right _ hpS)
  have hpP : p ∉ (paperDiscriminant h).natAbs.primeFactors :=
    fun hpP => hpQ (Finset.mem_union_left _ hpP)
  by_cases hprime : p.Prime
  · have hnotdiv : ¬ (p:ℤ) ∣ paperDiscriminant h := by
      intro hd
      exact hpP ((mem_paperExceptionalPrimes_iff h p).mpr ⟨hprime,hd⟩)
    simp [integerGoodPrimeFactor, integerPrimorialQuotientFactor, hprime, hnotdiv, hpS]
  · simp [integerGoodPrimeFactor, integerPrimorialQuotientFactor, hprime, hpS]

/-- The conditioned integer-source product factors into its normalized
quotient product and the common comparison zeta product. -/
theorem integerPrimorialDensityFactor_hasProd (m : ℕ) (h : Fin m → ℤ)
    (s : Fin m → ℂ) (S : Finset ℕ) (hshift : ∀ i, h i ≠ 0)
    (hs : ∀ i, 0 < (s i).re) :
    HasProd (integerPrimorialDensityFactor m h s S)
      ((∏' p : ℕ, integerPrimorialQuotientFactor m h s S p) *
        ∏ U ∈ shiftSubsetFamily h,
          (riemannZeta (1 + ∑ i ∈ U, s i)) ^ ((-1:ℤ)^U.card)) := by
  classical
  have hsum := integerPrimorialQuotient_summable_deviation m h s S hshift (fun i => (hs i).le)
  have hmul : Multipliable (integerPrimorialQuotientFactor m h s S) := by
    have hh := multipliable_one_add_of_summable hsum
    convert hh using 1
    funext p
    ring
  have hh := hmul.hasProd.mul (paperComparisonExtended_hasProd m h s hs)
  convert hh using 1
  funext p
  by_cases hp : p.Prime
  · have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
    have hv := paperComparisonFactor_ne_zero m h p s hp2 (fun i => (hs i).le)
    by_cases hpS : p ∈ S <;>
      simp [integerPrimorialDensityFactor, integerDensityFactor,
        integerPrimorialQuotientFactor, paperComparisonExtended, hp, hpS, hv]
  · by_cases hpS : p ∈ S <;>
      simp [integerPrimorialDensityFactor, integerDensityFactor,
        integerPrimorialQuotientFactor, paperComparisonExtended, hp, hpS]

#print axioms integerPrimorialQuotient_summable_deviation
#print axioms integerPrimorialDensityFactor_hasProd
end GoldbachEvenClasses
