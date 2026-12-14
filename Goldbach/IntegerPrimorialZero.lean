module
public import Goldbach.IntegerSingularSource
public import Goldbach.IntegerZeroFactor
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- Exact zero-frequency decomposition: excluded primes contribute inverse
comparison factors and all other primes retain integer singular factors. -/
theorem integerPrimorialQuotient_zero_tprod (m : ℕ) (h : Fin m → ℤ) (S : Finset ℕ)
    (hshift : ∀ i, h i ≠ 0) (hS : ∀ p ∈ S, p.Prime) :
    (∏' p : ℕ, integerPrimorialQuotientFactor m h (fun _ => 0) S p) =
      (∏ p ∈ S, ((1 - 1/(p:ℂ))^(shiftValues h).card)⁻¹) *
        (∏' p : ℕ, if p ∈ S then (1:ℂ) else integerSingularPrimeFactor m h p) := by
  classical
  let f : ℕ → ℂ := fun p => if p ∈ S then
    ((1 - 1/(p:ℂ))^(shiftValues h).card)⁻¹ else 1
  let g : ℕ → ℂ := fun p => if p ∈ S then 1 else integerSingularPrimeFactor m h p
  have hf : Multipliable f := by
    apply multipliable_of_hasFiniteMulSupport
    apply (Finset.finite_toSet S).subset
    intro p hp
    by_contra hn
    change f p ≠ 1 at hp
    change p ∉ S at hn
    simp [f, hn] at hp
  have hsum : Summable (fun p => ‖integerSingularPrimeFactor m h p - 1‖) :=
    integerSingularPrimeFactor_summable_deviation m h hshift
  have hg : Multipliable g :=
    multipliable_finite_override (integerSingularPrimeFactor m h) (fun _ => 1) S hsum
  have heq : integerPrimorialQuotientFactor m h (fun _ => 0) S = fun p => f p*g p := by
    funext p
    by_cases hpS : p ∈ S
    · have hp := hS p hpS
      simp [f, g, hpS, integerPrimorialQuotient_zero_excluded m h S p hp hpS]
    · by_cases hp : p.Prime <;>
        simp [integerPrimorialQuotientFactor, integerSingularPrimeFactor, f, g, hpS, hp]
  conv_lhs => rw [heq]
  rw [hf.tprod_mul hg]
  congr 1
  rw [tprod_eq_prod (s := S)]
  · apply Finset.prod_congr rfl
    intro p hp
    simp [f, hp]
  · intro p hp
    simp [f, hp]

#print axioms integerPrimorialQuotient_zero_tprod
end GoldbachEvenClasses
