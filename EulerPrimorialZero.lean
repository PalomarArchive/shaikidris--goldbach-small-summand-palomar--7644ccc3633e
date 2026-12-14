module
public import EulerPrimorialPolylog
@[expose] public section

namespace PrimeShifts
open Finset

/-- Exact primorial zero-frequency coefficient: the modified local factors
supply one inverse comparison factor per selected prime, and the rest of
the singular series is retained. No division by a singular factor occurs. -/
theorem primorialQuotient_zero_tprod (m : ℕ) (h : Fin m → ℤ) (S : Finset ℕ)
    (hshift : ∀ i, h i ≠ 0) (hS : ∀ p ∈ S, p.Prime) :
    (∏' p : ℕ, primorialQuotientFactor m h (fun _ => 0) S p) =
      (∏ p ∈ S, ((1 - 1 / ((p : ℝ) : ℂ)) ^ (shiftValues h).card)⁻¹) *
        (∏' p : ℕ, if p ∈ S then (1 : ℂ) else singularPrimeFactor m h p) := by
  classical
  let f : ℕ → ℂ := fun p => if p ∈ S then
    ((1 - 1 / ((p : ℝ) : ℂ)) ^ (shiftValues h).card)⁻¹ else 1
  let g : ℕ → ℂ := fun p => if p ∈ S then 1 else singularPrimeFactor m h p
  have hf : Multipliable f := by
    apply multipliable_of_hasFiniteMulSupport
    apply (Finset.finite_toSet S).subset
    intro p hp
    by_contra hn
    change f p ≠ 1 at hp
    change p ∉ S at hn
    simp [f, hn] at hp
  have hsum : Summable (fun p => ‖singularPrimeFactor m h p - 1‖) := by
    rw [← paperPrimeFactor_zero_eq_singular]
    exact paperPrimeFactor_summable_deviation m h (fun _ => 0) hshift (by simp)
  have hg : Multipliable g :=
    multipliable_finite_override (singularPrimeFactor m h) (fun _ => 1) S hsum
  have heq : primorialQuotientFactor m h (fun _ => 0) S = fun p => f p*g p := by
    funext p
    by_cases hpS : p ∈ S
    · have hp := hS p hpS
      have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
      have hz := paperComparisonFactor_zero m h p hp2
      simp [primorialQuotientFactor, paperComparisonExtended, f, g, hpS, hp, hz]
    · have hh := congrFun (paperPrimeFactor_zero_eq_singular m h) p
      simpa [primorialQuotientFactor, f, g, hpS] using hh
  conv_lhs => rw [heq]
  rw [hf.tprod_mul hg]
  congr 1
  rw [tprod_eq_prod (s := S)]
  · apply Finset.prod_congr rfl
    intro p hp
    simp [f, hp]
  · intro p hp
    simp [f, hp]

#print axioms primorialQuotient_zero_tprod
end PrimeShifts
