module
public import EulerExceptionalQuotient
@[expose] public section

namespace PrimeShifts
open Finset

/-- Exact source factor in the paper. -/
noncomputable def paperSourceFactor (m : ℕ) (h : Fin m → ℤ) (p : ℕ) (s : Fin m → ℂ) : ℂ :=
  1 + (∑ U ∈ residueSubsetFamily h p,
    (-1 : ℂ)^U.card * ((p : ℝ) : ℂ)^(-(∑ i ∈ U, s i))) / (((p : ℝ) : ℂ) - 1)

/-- Exact shift-grouped comparison factor in the paper. -/
noncomputable def paperComparisonFactor (m : ℕ) (h : Fin m → ℤ) (p : ℕ)
    (s : Fin m → ℂ) : ℂ :=
  ∏ a ∈ shiftValues h, ∏ U ∈ shiftBlockFamily h a,
    (1 - ((p : ℝ) : ℂ)^(-(1 + ∑ i ∈ U, s i))) ^ ((-1 : ℤ)^(U.card + 1))

/-- Finite products of exceptional factors obey the sum-of-reciprocals
bound, uniformly in the shifts and retained frequencies. -/
theorem paper_exceptional_product_bound (m : ℕ) (h : Fin m → ℤ)
    (s : Fin m → ℂ) (P : Finset ℕ) (hp : ∀ p ∈ P, 2 ≤ (p : ℝ))
    (hs : ∀ i, 0 ≤ (s i).re) :
    ‖∏ p ∈ P, paperSourceFactor m h p s / paperComparisonFactor m h p s‖ ≤
      Real.exp (6 * (2 : ℝ)^m * ∑ p ∈ P, (1 / (p : ℝ))) := by
  rw [Complex.norm_prod]
  calc
    _ ≤ ∏ p ∈ P, Real.exp (6 * (2 : ℝ)^m / p) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro p hpP
      exact paper_exceptional_local_bound m h p s (hp p hpP) hs
    _ = Real.exp (∑ p ∈ P, 6 * (2 : ℝ)^m / p) := by rw [Real.exp_sum]
    _ = _ := by congr 1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring

/-- The same finite-product bound for primes whose source factor is replaced
by one in the small-primorial construction. -/
theorem paper_primorial_product_bound (m : ℕ) (h : Fin m → ℤ)
    (s : Fin m → ℂ) (P : Finset ℕ) (hp : ∀ p ∈ P, 2 ≤ (p : ℝ))
    (hs : ∀ i, 0 ≤ (s i).re) :
    ‖∏ p ∈ P, (1 : ℂ) / paperComparisonFactor m h p s‖ ≤
      Real.exp (6 * (2 : ℝ)^m * ∑ p ∈ P, (1 / (p : ℝ))) := by
  rw [Complex.norm_prod]
  calc
    _ ≤ ∏ p ∈ P, Real.exp (6 * (2 : ℝ)^m / p) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro p hpP
      exact paper_primorial_local_bound m h p s (hp p hpP) hs
    _ = Real.exp (∑ p ∈ P, 6 * (2 : ℝ)^m / p) := by rw [Real.exp_sum]
    _ = _ := by congr 1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring

#print axioms paper_exceptional_product_bound
#print axioms paper_primorial_product_bound
end PrimeShifts
