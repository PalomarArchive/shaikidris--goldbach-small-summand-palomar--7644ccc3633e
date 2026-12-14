module
public import EulerExceptionalDeviation
@[expose] public section

namespace PrimeShifts
open Finset

/-- The product over any finite exceptional set has additive frequency
variation controlled by reciprocal-prime and logarithmic-prime sums. -/
theorem exceptional_product_frequency_bound (m : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (h : Fin m → ℤ) (s : Fin m → ℂ) (δ : ℝ) (P : Finset ℕ),
      0 ≤ δ → (∀ i, 0 ≤ (s i).re) → (∀ i, ‖s i‖ ≤ δ) →
      (∀ p ∈ P, 2 ≤ (p : ℝ)) →
      ‖(∏ p ∈ P, paperSourceFactor m h p s / paperComparisonFactor m h p s) -
        (∏ p ∈ P, paperSourceFactor m h p (fun _ => 0) /
          paperComparisonFactor m h p (fun _ => 0))‖ ≤
      (A * δ * ∑ p ∈ P, Real.log p / p) *
        Real.exp (B * ∑ p ∈ P, 1 / (p : ℝ)) := by
  obtain ⟨A, hA, hfreq⟩ := paper_local_frequency_variation m
  obtain ⟨C, hC, hdev⟩ := paper_local_uniform_deviation m
  refine ⟨A, 2 * C, hA, by positivity, ?_⟩
  intro h s δ P hδ hs hnorm hp
  let f := fun p => paperSourceFactor m h p s / paperComparisonFactor m h p s
  let g := fun p => paperSourceFactor m h p (fun _ => 0) / paperComparisonFactor m h p (fun _ => 0)
  have hU : (∑ p ∈ P, ‖f p - g p‖) ≤ A * δ * ∑ p ∈ P, Real.log p / p := by
    calc
      _ ≤ ∑ p ∈ P, (A * δ) * (Real.log p / p) := by
        apply Finset.sum_le_sum
        intro p hpP
        have hh := hfreq h p s δ (hp p hpP) hδ hs hnorm
        dsimp [f, g]
        convert hh using 1
        ring
      _ = _ := by rw [Finset.mul_sum]
  have hV : (∑ p ∈ P, (‖f p - 1‖ + ‖g p - 1‖)) ≤
      (2 * C) * ∑ p ∈ P, 1 / (p : ℝ) := by
    calc
      _ ≤ ∑ p ∈ P, (2 * C) * (1 / (p : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hpP
        have hf := hdev h p s (hp p hpP) hs
        have hg := hdev h p (fun _ => 0) (hp p hpP) (by simp)
        dsimp [f, g]
        calc
          _ ≤ C / (p : ℝ) + C / (p : ℝ) := by gcongr
          _ = _ := by ring
      _ = _ := by rw [Finset.mul_sum]
  have hU0 : 0 ≤ ∑ p ∈ P, ‖f p - g p‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hUupper : 0 ≤ A * δ * ∑ p ∈ P, Real.log p / p := hU0.trans hU
  have hb := norm_prod_sub_prod_le_exp P f g
  exact hb.trans (mul_le_mul hU (Real.exp_le_exp.mpr hV) (Real.exp_pos _).le hUupper)

#print axioms exceptional_product_frequency_bound
end PrimeShifts
