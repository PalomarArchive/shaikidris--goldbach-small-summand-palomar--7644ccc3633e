module
public import EulerExceptionalProducts
public import Mathlib.Analysis.PSeries
@[expose] public section

namespace PrimeShifts
open Finset

/-- Uniform bound for every finite product of good-prime factors, with no
nonvanishing assumption on source factors. -/
theorem paper_goodPrime_product_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : Fin m → ℤ) (s : Fin m → ℂ) (P : Finset ℕ),
      (∀ i, h i ≠ 0) → (∀ i, 0 ≤ (s i).re) →
      (∀ p ∈ P, 2 ≤ (p : ℝ) ∧ ¬ (p : ℤ) ∣ paperDiscriminant h) →
      ‖∏ p ∈ P, paperSourceFactor m h p s / paperComparisonFactor m h p s‖ ≤
        Real.exp (C * ∑ p ∈ P, (1 / (p : ℝ)^2)) := by
  obtain ⟨C, hC, hc⟩ := paper_discriminant_goodPrime_local_bound m
  refine ⟨C, hC, ?_⟩
  intro h s P hshift hs hp
  have hlocal (p : ℕ) (hpP : p ∈ P) :
      ‖paperSourceFactor m h p s / paperComparisonFactor m h p s‖ ≤
        Real.exp (C / (p : ℝ)^2) := by
    have he := hc h p s (hp p hpP).1 hshift (hp p hpP).2 hs
    change ‖paperSourceFactor m h p s / paperComparisonFactor m h p s - 1‖ ≤ _ at he
    have ht := norm_add_le (paperSourceFactor m h p s / paperComparisonFactor m h p s - 1) 1
    simp only [sub_add_cancel, norm_one] at ht
    calc
      _ ≤ C / (p : ℝ)^2 + 1 := by linarith
      _ ≤ _ := Real.add_one_le_exp _
  rw [Complex.norm_prod]
  calc
    _ ≤ ∏ p ∈ P, Real.exp (C / (p : ℝ)^2) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      exact hlocal
    _ = Real.exp (∑ p ∈ P, C / (p : ℝ)^2) := by rw [Real.exp_sum]
    _ = _ := by congr 1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring

/-- All finite reciprocal-square sums are bounded by the convergent
p-series, uniformly in the chosen set of prime indices. -/
theorem reciprocal_square_finite_bound (P : Finset ℕ) :
    ∑ p ∈ P, (1 / (p : ℝ)^2) ≤ ∑' n : ℕ, (1 / (n : ℝ)^2) := by
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  exact hsum.sum_le_tsum P (fun n _ => by positivity)

/-- A single constant bounds every good-prime partial product for a fixed
coordinate count, independently of offsets, frequencies, and the prime set. -/
theorem paper_goodPrime_product_uniform (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (h : Fin m → ℤ) (s : Fin m → ℂ) (P : Finset ℕ),
      (∀ i, h i ≠ 0) → (∀ i, 0 ≤ (s i).re) →
      (∀ p ∈ P, 2 ≤ (p : ℝ) ∧ ¬ (p : ℤ) ∣ paperDiscriminant h) →
      ‖∏ p ∈ P, paperSourceFactor m h p s / paperComparisonFactor m h p s‖ ≤ K := by
  obtain ⟨C, hC, hc⟩ := paper_goodPrime_product_bound m
  refine ⟨Real.exp (C * ∑' n : ℕ, (1 / (n : ℝ)^2)), Real.exp_pos _, ?_⟩
  intro h s P hshift hs hp
  exact (hc h s P hshift hs hp).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (reciprocal_square_finite_bound P) hC))

#print axioms paper_goodPrime_product_uniform
#print axioms paper_goodPrime_product_bound
#print axioms reciprocal_square_finite_bound
end PrimeShifts
