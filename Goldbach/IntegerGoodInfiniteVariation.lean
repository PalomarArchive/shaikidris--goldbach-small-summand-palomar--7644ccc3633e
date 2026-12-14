module
public import Goldbach.IntegerGoodCutoff
public import Goldbach.IntegerGoodConvergence
public import EulerGoodInfiniteVariation
@[expose] public section

namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- The finite cutoff bound passes to the sum over all good primes. -/
theorem integerGoodPrime_frequency_tsum_cutoff (m : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (h : Fin m → ℤ) (s : Fin m → ℂ) (δ : ℝ) (K : ℕ),
      0 ≤ δ → 1 ≤ K → (∀ i, h i ≠ 0) → (∀ i, 0 ≤ (s i).re) →
      (∀ i, ‖s i‖ ≤ δ) →
      (∑' p : ℕ, ‖integerGoodPrimeFactor m h s p - integerGoodPrimeFactor m h (fun _ => 0) p‖) ≤
        A * δ * (Real.log K * (1 + Real.log K)) + B / K := by
  classical
  obtain ⟨A, B, hA, hB, hc⟩ := integer_goodPrime_frequency_sum_cutoff m
  refine ⟨A, B, hA, hB, ?_⟩
  intro h s δ K hδ hK hshift hs hnorm
  apply Real.tsum_le_of_sum_le (fun p => norm_nonneg _)
  intro P
  let Good := fun p : ℕ => p.Prime ∧ ¬ (p : ℤ) ∣ paperDiscriminant h
  let Q := P.filter Good
  have hQ (p : ℕ) (hp : p ∈ Q) :
      p.Prime ∧ ¬ (p : ℤ) ∣ paperDiscriminant h := by
    exact (Finset.mem_filter.mp hp).2
  have hsum : (∑ p ∈ P, ‖integerGoodPrimeFactor m h s p - integerGoodPrimeFactor m h (fun _ => 0) p‖) =
      ∑ p ∈ Q, ‖integerSourceFactor m h p s / paperComparisonFactor m h p s -
        integerSourceFactor m h p (fun _ => 0) / paperComparisonFactor m h p (fun _ => 0)‖ := by
    dsimp [Q]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hh : Good p
    · simp [integerGoodPrimeFactor, Good, hh]
    · simp [integerGoodPrimeFactor, Good, hh]
  rw [hsum]
  exact hc h s δ K Q hδ hK hshift hs hnorm hQ

/-- A coordinate-count constant bounds the sum of good-prime deviations
from one, uniformly in the shifts and frequencies. -/
theorem integerGoodPrime_deviation_uniform (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : Fin m → ℤ) (s : Fin m → ℂ),
      (∀ i, h i ≠ 0) → (∀ i, 0 ≤ (s i).re) →
      (∑' p : ℕ, ‖integerGoodPrimeFactor m h s p - 1‖) ≤ C := by
  classical
  obtain ⟨C, hC, hc⟩ := integer_goodPrime_quotient_uniform m
  let S : ℝ := ∑' n : ℕ, 1 / (n : ℝ)^2
  have hS : 0 ≤ S := tsum_nonneg (fun _ => by positivity)
  refine ⟨C * S, mul_nonneg hC hS, ?_⟩
  intro h s hshift hs
  have hpoint (p : ℕ) : ‖integerGoodPrimeFactor m h s p - 1‖ ≤ C / (p : ℝ)^2 := by
    by_cases hp : p.Prime ∧ ¬ (p : ℤ) ∣ paperDiscriminant h
    · have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
      simpa [integerGoodPrimeFactor, hp, integerSourceFactor, paperComparisonFactor] using
        hc h p s hp.1 hshift hp.2 hs
    · simp only [integerGoodPrimeFactor, hp, ↓reduceIte, sub_self, norm_zero]
      exact div_nonneg hC (sq_nonneg _)
  apply Real.tsum_le_of_sum_le (fun p => norm_nonneg _)
  intro P
  calc
    _ ≤ ∑ p ∈ P, C * (1 / (p : ℝ)^2) := by
      apply Finset.sum_le_sum
      intro p hpP
      convert hpoint p using 1
      ring
    _ = C * ∑ p ∈ P, 1 / (p : ℝ)^2 := by rw [Finset.mul_sum]
    _ ≤ C * S := mul_le_mul_of_nonneg_left (reciprocal_square_finite_bound P) hC

/-- Uniform zero-frequency variation of the complete good-prime product,
obtained from the cutoff method without a derivative hypothesis. -/
theorem integerGoodPrime_product_frequency_cutoff (m : ℕ) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (h : Fin m → ℤ) (s : Fin m → ℂ) (δ : ℝ) (K : ℕ),
      0 ≤ δ → 1 ≤ K → (∀ i, h i ≠ 0) → (∀ i, 0 ≤ (s i).re) →
      (∀ i, ‖s i‖ ≤ δ) →
      ‖(∏' p : ℕ, integerGoodPrimeFactor m h s p) -
        (∏' p : ℕ, integerGoodPrimeFactor m h (fun _ => 0) p)‖ ≤
      (A * δ * (Real.log K * (1 + Real.log K)) + B / K) * Real.exp (2 * C) := by
  obtain ⟨A, B, hA, hB, hcut⟩ := integerGoodPrime_frequency_tsum_cutoff m
  obtain ⟨C, hC, hdev⟩ := integerGoodPrime_deviation_uniform m
  refine ⟨A, B, C, hA, hB, hC, ?_⟩
  intro h s δ K hδ hK hshift hs hnorm
  let f := integerGoodPrimeFactor m h s
  let g := integerGoodPrimeFactor m h (fun _ => 0)
  have hf : Summable (fun p => ‖f p - 1‖) :=
    integerGoodPrimeFactor_summable_deviation m h s hshift hs
  have hg : Summable (fun p => ‖g p - 1‖) :=
    integerGoodPrimeFactor_summable_deviation m h (fun _ => 0) hshift (by simp)
  have hdiff : Summable (fun p => ‖f p - g p‖) := by
    apply (hf.add hg).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro p
    have hh := norm_sub_le (f p - 1) (g p - 1)
    have hid : (f p - 1) - (g p - 1) = f p - g p := by ring
    rw [hid] at hh
    exact hh
  have hU : (∑' p, ‖f p - g p‖) ≤
      A * δ * (Real.log K * (1 + Real.log K)) + B / K :=
    hcut h s δ K hδ hK hshift hs hnorm
  have hV : (∑' p, (‖f p - 1‖ + ‖g p - 1‖)) ≤ 2 * C := by
    rw [Summable.tsum_add hf hg]
    have h1 := hdev h s hshift hs
    have h0 := hdev h (fun _ => 0) hshift (by simp)
    linarith
  have hU0 : 0 ≤ ∑' p, ‖f p - g p‖ := tsum_nonneg (fun _ => norm_nonneg _)
  have hproduct := norm_hasProd_sub_hasProd_le_exp f g (∏' p, f p) (∏' p, g p)
    (∑' p, ‖f p - g p‖) (∑' p, (‖f p - 1‖ + ‖g p - 1‖))
    (integerGoodPrimeFactor_multipliable m h s hshift hs).hasProd
    (integerGoodPrimeFactor_multipliable m h (fun _ => 0) hshift (by simp)).hasProd
    hdiff.hasSum (hf.add hg).hasSum
  exact hproduct.trans (mul_le_mul hU (Real.exp_le_exp.mpr hV) (Real.exp_pos _).le (hU0.trans hU))

#print axioms integerGoodPrime_product_frequency_cutoff
#print axioms integerGoodPrime_deviation_uniform
#print axioms integerGoodPrime_frequency_tsum_cutoff
end GoldbachEvenClasses
