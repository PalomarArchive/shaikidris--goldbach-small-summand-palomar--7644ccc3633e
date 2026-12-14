module
public import Goldbach.IntegerMaskedGood
public import Goldbach.IntegerProductVariation
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- The conditioned integer quotient product splits into masked good
primes and the finite union of discriminant and conditioning primes. -/
theorem integerPrimorialQuotient_tprod_split (m : ℕ) (h : Fin m → ℤ)
    (s : Fin m → ℂ) (S : Finset ℕ) (hshift : ∀ i, h i ≠ 0)
    (hs : ∀ i, 0 ≤ (s i).re) :
    (∏' p : ℕ, integerPrimorialQuotientFactor m h s S p) =
      (∏' p : ℕ, integerMaskedGoodFactor m h s S p) *
        ∏ p ∈ ((paperDiscriminant h).natAbs.primeFactors ∪ S),
          integerPrimorialQuotientFactor m h s S p := by
  classical
  let P := (paperDiscriminant h).natAbs.primeFactors
  let Q := P ∪ S
  let f := integerMaskedGoodFactor m h s S
  let g := fun p => if p ∈ Q then integerPrimorialQuotientFactor m h s S p else 1
  have hf : Multipliable f := by
    exact multipliable_finite_override (integerGoodPrimeFactor m h s) (fun _ => 1) S
      (integerGoodPrimeFactor_summable_deviation m h s hshift hs)
  have hg : Multipliable g := by
    apply multipliable_of_hasFiniteMulSupport
    apply (Finset.finite_toSet Q).subset
    intro p hp
    by_contra hn
    change g p ≠ 1 at hp
    change p ∉ Q at hn
    simp [g, hn] at hp
  have heq : integerPrimorialQuotientFactor m h s S = fun p => f p * g p := by
    funext p
    by_cases hpS : p ∈ S
    · have hpQ : p ∈ Q := mem_union_right P hpS
      simp [f, g, integerMaskedGoodFactor, hpS, hpQ]
    · by_cases hpP : p ∈ P
      · have hpQ : p ∈ Q := mem_union_left S hpP
        have hpDiv := (mem_paperExceptionalPrimes_iff h p).mp hpP
        simp [f, g, integerMaskedGoodFactor, integerGoodPrimeFactor,
          integerPrimorialQuotientFactor, hpS, hpQ, hpDiv.1, hpDiv.2]
      · have hpQ : p ∉ Q := by simp [Q, hpP, hpS]
        by_cases hpprime : p.Prime
        · have hnotdiv : ¬ (p:ℤ) ∣ paperDiscriminant h := by
            intro hd
            exact hpP ((mem_paperExceptionalPrimes_iff h p).mpr ⟨hpprime,hd⟩)
          simp [f, g, integerMaskedGoodFactor, integerGoodPrimeFactor,
            integerPrimorialQuotientFactor, hpS, hpQ, hpprime, hnotdiv]
        · simp [f, g, integerMaskedGoodFactor, integerGoodPrimeFactor,
            integerPrimorialQuotientFactor, hpS, hpQ, hpprime]
  conv_lhs => rw [heq]
  rw [hf.tprod_mul hg]
  congr 1
  rw [tprod_eq_prod (s := Q)]
  · apply Finset.prod_congr rfl
    intro p hp
    simp [g, hp]
  · intro p hp
    simp [g, hp]

#print axioms integerPrimorialQuotient_tprod_split
end GoldbachEvenClasses
