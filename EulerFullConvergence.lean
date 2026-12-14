module
public import EulerGoodConvergence
@[expose] public section

namespace PrimeShifts
open Finset

/-- The discriminant of a finite set of distinct integer values is nonzero. -/
theorem paperDiscriminant_ne_zero {ι : Type*} [Fintype ι] (h : ι → ℤ) :
    paperDiscriminant h ≠ 0 := by
  classical
  unfold paperDiscriminant
  apply Finset.prod_ne_zero_iff.mpr
  intro ab hab
  have hlt : ab.1 < ab.2 := (Finset.mem_filter.mp hab).2
  exact abs_ne_zero.mpr (sub_ne_zero.mpr (ne_of_lt hlt))

/-- The exceptional primes form the prime-factor set of the discriminant. -/
theorem mem_paperExceptionalPrimes_iff {ι : Type*} [Fintype ι]
    (h : ι → ℤ) (p : ℕ) :
    p ∈ (paperDiscriminant h).natAbs.primeFactors ↔
      p.Prime ∧ (p : ℤ) ∣ paperDiscriminant h := by
  rw [Nat.mem_primeFactors]
  have hn : (paperDiscriminant h).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (paperDiscriminant_ne_zero h)
  rw [Int.natCast_dvd]
  exact ⟨fun ⟨ha, hb, _⟩ => ⟨ha, hb⟩, fun ⟨ha, hb⟩ => ⟨ha, hb, hn⟩⟩

/-- Source/comparison factor at exceptional primes, and one elsewhere. -/
noncomputable def exceptionalPrimeFactor (m : ℕ) (h : Fin m → ℤ)
    (s : Fin m → ℂ) (p : ℕ) : ℂ :=
  if p ∈ (paperDiscriminant h).natAbs.primeFactors then
    paperSourceFactor m h p s / paperComparisonFactor m h p s else 1

/-- Only finitely many exceptional factors are different from one. -/
theorem exceptionalPrimeFactor_multipliable (m : ℕ) (h : Fin m → ℤ)
    (s : Fin m → ℂ) : Multipliable (exceptionalPrimeFactor m h s) := by
  classical
  apply multipliable_of_hasFiniteMulSupport
  apply (show Set.Finite ((paperDiscriminant h).natAbs.primeFactors : Set ℕ) from Finset.finite_toSet _).subset
  intro p hp
  by_contra hnot
  change exceptionalPrimeFactor m h s p ≠ 1 at hp
  change p ∉ (paperDiscriminant h).natAbs.primeFactors at hnot
  simp only [exceptionalPrimeFactor, hnot, ↓reduceIte] at hp
  exact hp rfl

/-- The paper's factor at primes, extended by one to composite indices. -/
noncomputable def paperPrimeFactor (m : ℕ) (h : Fin m → ℤ)
    (s : Fin m → ℂ) (p : ℕ) : ℂ :=
  if p.Prime then paperSourceFactor m h p s / paperComparisonFactor m h p s else 1

/-- Good and exceptional factors multiply to the complete prime factor. -/
theorem paperPrimeFactor_split (m : ℕ) (h : Fin m → ℤ)
    (s : Fin m → ℂ) (p : ℕ) :
    paperPrimeFactor m h s p = goodPrimeFactor m h s p * exceptionalPrimeFactor m h s p := by
  classical
  have heq := mem_paperExceptionalPrimes_iff h p
  by_cases hp : p.Prime
  · by_cases hd : (p : ℤ) ∣ paperDiscriminant h
    · have hm : p ∈ (paperDiscriminant h).natAbs.primeFactors := heq.mpr ⟨hp, hd⟩
      simp only [paperPrimeFactor, goodPrimeFactor, exceptionalPrimeFactor, hp, hd,
        not_true_eq_false, and_false, ↓reduceIte, hm, one_mul]
    · have hm : p ∉ (paperDiscriminant h).natAbs.primeFactors := by
        intro hm; exact hd (heq.mp hm).2
      simp only [paperPrimeFactor, goodPrimeFactor, exceptionalPrimeFactor, hp, hd,
        not_false_eq_true, and_self, ↓reduceIte, hm, mul_one]
  · have hm : p ∉ (paperDiscriminant h).natAbs.primeFactors := by
      intro hm; exact hp (heq.mp hm).1
    simp only [paperPrimeFactor, goodPrimeFactor, exceptionalPrimeFactor, hp,
      false_and, ↓reduceIte, hm, mul_one]

/-- The complete Euler product exists, retaining the possibility of zero
exceptional factors. -/
theorem paperPrimeFactor_multipliable (m : ℕ) (h : Fin m → ℤ) (s : Fin m → ℂ)
    (hshift : ∀ i, h i ≠ 0) (hs : ∀ i, 0 ≤ (s i).re) :
    Multipliable (paperPrimeFactor m h s) := by
  have hm := (goodPrimeFactor_multipliable m h s hshift hs).mul
    (exceptionalPrimeFactor_multipliable m h s)
  convert hm using 1
  funext p
  exact paperPrimeFactor_split m h s p

#print axioms paperPrimeFactor_split
#print axioms paperPrimeFactor_multipliable
#print axioms paperDiscriminant_ne_zero
#print axioms mem_paperExceptionalPrimes_iff
#print axioms exceptionalPrimeFactor_multipliable
end PrimeShifts
