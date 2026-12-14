module
public import EulerDiscriminant
public import EulerSignedPower
@[expose] public section

namespace PrimeShifts
open Finset

/-- Uniform good-prime bound for the exact density factor and grouped
comparison product appearing in (A.4). The excluded divisor is the
coordinate-indexed product of shifts and unequal differences. -/
theorem paper_goodPrime_local_factor_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : Fin m → ℤ) (p : ℕ) (s : Fin m → ℂ),
      2 ≤ (p : ℝ) → ¬ (p : ℤ) ∣ coordinateDiscriminant h →
      (∀ i, 0 ≤ (s i).re) →
      ‖(1 + (∑ U ∈ residueSubsetFamily h p,
        (-1 : ℂ)^U.card * ((p : ℝ) : ℂ)^(-(∑ i ∈ U, s i))) /
          (((p : ℝ) : ℂ) - 1)) /
        (∏ a ∈ shiftValues h, ∏ U ∈ shiftBlockFamily h a,
          (1 - ((p : ℝ) : ℂ)^(-(1 + ∑ i ∈ U, s i))) ^
            ((-1 : ℤ)^(U.card + 1))) - 1‖ ≤ C / (p : ℝ)^2 := by
  obtain ⟨C, hC, hc⟩ := coordinateDiscriminant_uniform_bound m
  refine ⟨C, hC, ?_⟩
  intro h p s hp hdisc hs
  have hp0 : 0 < (p : ℝ) := by linarith
  have hbound := hc h p s hp hdisc hs
  dsimp only at hbound
  rw [primeSourceFamily_as_sumPrimePowers _ _ _ hp0,
      localComparison_as_paper_product _ _ _ hp0] at hbound
  exact hbound

#print axioms paper_goodPrime_local_factor_bound
end PrimeShifts
