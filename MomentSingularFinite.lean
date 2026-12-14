module
public import MomentSingularNormalization
@[expose] public section
namespace PrimeShifts
open Finset

/-- Exact finite singular-series normalization from the probability of the
manuscript's reduced residue classes. No nonvanishing of the class count is
assumed. -/
theorem finite_singular_product_eq_reduced_probability {m : ℕ}
    (h : Fin m → ℤ) (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) :
    let W := ∏ p ∈ s, p
    (∏ p ∈ s, singularPrimeFactor m h p) =
      (((((reducedShiftClasses W).filter
        (fun x => ∀ i, shiftGoodInClass W x (h i))).card : ℂ) / (W.totient : ℂ)) *
        (∏ p ∈ s, (p:ℂ) / ((p:ℂ)-1)) ^ ((shiftValues h).card)) := by
  classical
  dsimp only
  have hprob := reducedClass_prime_product_probability h s hp
  have hprobC :
      (((((reducedShiftClasses (∏ p ∈ s, p)).filter
        (fun x => ∀ i, shiftGoodInClass (∏ p ∈ s, p) x (h i))).card : ℝ) /
        ((∏ p ∈ s, p).totient : ℝ) : ℝ) : ℂ) =
      ∏ p ∈ s, (((((p - ((occupiedNonzeroResidues h p).card + 1) : ℕ) : ℝ) /
        ((p-1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
    exact_mod_cast hprob
  simp only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_prod] at hprobC
  rw [hprobC, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hs
  have hpp := hp p hs
  letI : NeZero p := ⟨hpp.ne_zero⟩
  rw [singular_factor_eq_reduced_probability h p hpp, allowedZMod_card,
    occupiedZMod_card_eq, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hpp.ne_zero)]
  simp only [Nat.cast_one]

#print axioms finite_singular_product_eq_reduced_probability
end PrimeShifts
