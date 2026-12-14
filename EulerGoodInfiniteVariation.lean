module
public import EulerGoodCutoff
@[expose] public section

namespace PrimeShifts
open Finset

/-- The finite cutoff bound passes to the sum over all good primes. -/
theorem goodPrime_frequency_tsum_cutoff (m : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (h : Fin m → ℤ) (s : Fin m → ℂ) (δ : ℝ) (K : ℕ),
      0 ≤ δ → 1 ≤ K → (∀ i, h i ≠ 0) → (∀ i, 0 ≤ (s i).re) →
      (∀ i, ‖s i‖ ≤ δ) →
      (∑' p : ℕ, ‖goodPrimeFactor m h s p - goodPrimeFactor m h (fun _ => 0) p‖) ≤
        A * δ * (Real.log K * (1 + Real.log K)) + B / K := by
  classical
  obtain ⟨A, B, hA, hB, hc⟩ := goodPrime_frequency_sum_cutoff m
  refine ⟨A, B, hA, hB, ?_⟩
  intro h s δ K hδ hK hshift hs hnorm
  apply Real.tsum_le_of_sum_le (fun p => norm_nonneg _)
  intro P
  let Good := fun p : ℕ => p.Prime ∧ ¬ (p : ℤ) ∣ paperDiscriminant h
  let Q := P.filter Good
  have hQ (p : ℕ) (hp : p ∈ Q) :
      2 ≤ (p : ℝ) ∧ ¬ (p : ℤ) ∣ paperDiscriminant h := by
    have hp' := (Finset.mem_filter.mp hp).2
    constructor
    · exact_mod_cast hp'.1.two_le
    · exact hp'.2
  have hsum : (∑ p ∈ P, ‖goodPrimeFactor m h s p - goodPrimeFactor m h (fun _ => 0) p‖) =
      ∑ p ∈ Q, ‖paperSourceFactor m h p s / paperComparisonFactor m h p s -
        paperSourceFactor m h p (fun _ => 0) / paperComparisonFactor m h p (fun _ => 0)‖ := by
    dsimp [Q]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hh : Good p
    · simp [goodPrimeFactor, Good, hh]
    · simp [goodPrimeFactor, Good, hh]
  rw [hsum]
  exact hc h s δ K Q hδ hK hshift hs hnorm hQ

/-- A coordinate-count constant bounds the sum of good-prime deviations
from one, uniformly in the shifts and frequencies. -/
theorem goodPrime_deviation_uniform (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : Fin m → ℤ) (s : Fin m → ℂ),
      (∀ i, h i ≠ 0) → (∀ i, 0 ≤ (s i).re) →
      (∑' p : ℕ, ‖goodPrimeFactor m h s p - 1‖) ≤ C := by
  classical
  obtain ⟨C, hC, hc⟩ := paper_discriminant_goodPrime_local_bound m
  let S : ℝ := ∑' n : ℕ, 1 / (n : ℝ)^2
  have hS : 0 ≤ S := tsum_nonneg (fun _ => by positivity)
  refine ⟨C * S, mul_nonneg hC hS, ?_⟩
  intro h s hshift hs
  have hpoint (p : ℕ) : ‖goodPrimeFactor m h s p - 1‖ ≤ C / (p : ℝ)^2 := by
    by_cases hp : p.Prime ∧ ¬ (p : ℤ) ∣ paperDiscriminant h
    · have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
      simpa [goodPrimeFactor, hp, paperSourceFactor, paperComparisonFactor] using
        hc h p s hp2 hshift hp.2 hs
    · simp only [goodPrimeFactor, hp, ↓reduceIte, sub_self, norm_zero]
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
theorem goodPrime_product_frequency_cutoff (m : ℕ) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (h : Fin m → ℤ) (s : Fin m → ℂ) (δ : ℝ) (K : ℕ),
      0 ≤ δ → 1 ≤ K → (∀ i, h i ≠ 0) → (∀ i, 0 ≤ (s i).re) →
      (∀ i, ‖s i‖ ≤ δ) →
      ‖(∏' p : ℕ, goodPrimeFactor m h s p) -
        (∏' p : ℕ, goodPrimeFactor m h (fun _ => 0) p)‖ ≤
      (A * δ * (Real.log K * (1 + Real.log K)) + B / K) * Real.exp (2 * C) := by
  obtain ⟨A, B, hA, hB, hcut⟩ := goodPrime_frequency_tsum_cutoff m
  obtain ⟨C, hC, hdev⟩ := goodPrime_deviation_uniform m
  refine ⟨A, B, C, hA, hB, hC, ?_⟩
  intro h s δ K hδ hK hshift hs hnorm
  let f := goodPrimeFactor m h s
  let g := goodPrimeFactor m h (fun _ => 0)
  have hf : Summable (fun p => ‖f p - 1‖) :=
    goodPrimeFactor_summable_deviation m h s hshift hs
  have hg : Summable (fun p => ‖g p - 1‖) :=
    goodPrimeFactor_summable_deviation m h (fun _ => 0) hshift (by simp)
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
    (goodPrimeFactor_multipliable m h s hshift hs).hasProd
    (goodPrimeFactor_multipliable m h (fun _ => 0) hshift (by simp)).hasProd
    hdiff.hasSum (hf.add hg).hasSum
  exact hproduct.trans (mul_le_mul hU (Real.exp_le_exp.mpr hV) (Real.exp_pos _).le (hU0.trans hU))

#print axioms goodPrime_product_frequency_cutoff
#print axioms goodPrime_deviation_uniform
#print axioms goodPrime_frequency_tsum_cutoff
end PrimeShifts
