module
public import Goldbach.SourceQuadratic
public import EulerGoodProducts
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- The integer-source comparison quotient has the same uniform O(p⁻²)
good-prime decay as the existing prime-source quotient. -/
theorem integer_goodPrime_quotient_uniform (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : Fin m → ℤ) (p : ℕ) (s : Fin m → ℂ),
      p.Prime → (∀ i, h i ≠ 0) → ¬ (p:ℤ) ∣ paperDiscriminant h →
      (∀ i, 0 ≤ (s i).re) →
      ‖integerSourceFactor m h p s / paperComparisonFactor m h p s - 1‖ ≤ C / (p:ℝ)^2 := by
  obtain ⟨C,hC,hgood⟩ := paper_discriminant_goodPrime_local_bound m
  let A : ℝ := Real.exp (3*(2:ℝ)^m)
  refine ⟨C + (2:ℝ)^(m+1)*A, by positivity, ?_⟩
  intro h p s hp hshift hdisc hs
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p:ℝ) := by linarith
  have hnon := (paperDiscriminant_good h p hshift hdisc).1
  have hd := integer_prime_source_quadratic_error h p hp hnon s hs
  have hg := hgood h p s hp2 hshift hdisc hs
  change ‖paperSourceFactor m h p s / paperComparisonFactor m h p s - 1‖ ≤ C / (p:ℝ)^2 at hg
  have hi := paper_primorial_local_bound m h p s hp2 hs
  change ‖(1:ℂ) / paperComparisonFactor m h p s‖ ≤ Real.exp (6 * (2:ℝ)^m / p) at hi
  have harg : 6 * (2:ℝ)^m / p ≤ 3 * (2:ℝ)^m := by
    apply (div_le_iff₀ hp0).2
    have ht : 0 ≤ (2:ℝ)^m := by positivity
    nlinarith
  have hiA : ‖(1:ℂ) / paperComparisonFactor m h p s‖ ≤ A :=
    hi.trans (Real.exp_le_exp.mpr harg)
  have hdecomp : integerSourceFactor m h p s / paperComparisonFactor m h p s - 1 =
      (paperSourceFactor m h p s / paperComparisonFactor m h p s - 1) +
      ((integerSourceFactor m h p s - paperSourceFactor m h p s) *
        ((1:ℂ) / paperComparisonFactor m h p s)) := by ring
  rw [hdecomp]
  have ht := norm_add_le (paperSourceFactor m h p s / paperComparisonFactor m h p s - 1)
    ((integerSourceFactor m h p s - paperSourceFactor m h p s) *
      ((1:ℂ) / paperComparisonFactor m h p s))
  rw [norm_mul] at ht
  have hmul := mul_le_mul hd hiA (norm_nonneg _) (by positivity : 0 ≤ (2:ℝ)^(m+1)/(p:ℝ)^2)
  have hsum := add_le_add hg hmul
  calc
    _ ≤ _ := ht
    _ ≤ C / (p:ℝ)^2 + ((2:ℝ)^(m+1)/(p:ℝ)^2)*A := hsum
    _ = _ := by ring

#print axioms integer_goodPrime_quotient_uniform
end GoldbachEvenClasses
