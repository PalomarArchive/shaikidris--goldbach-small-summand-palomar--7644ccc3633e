module
public import MomentDivisorSumBridge
@[expose] public section
namespace PrimeShifts
open Finset

/-- The full manuscript-shaped subset weight, written as finite products
of positive divisor sets of the nonzero signed targets. -/
noncomputable def fullSimplexDivisorWeight (n M : ℕ) (w χ : ℝ → ℝ) (L : ℝ)
    (J : Finset ℤ) : ℝ :=
  ∑ S ∈ J.powerset,
    ∑ d ∈ allShiftDivisorTuples (S.orderEmbOfFin rfl) n,
      divisorCoefficient (truncatedCumulativeSimplexTest M w χ L S.card) d

/-- The bounded concrete weight used in deletion equals the full divisor
weight when all target values are nonzero and the support cutoff applies. -/
theorem simplexFullWeight_eq_fullDivisorWeight {N n M : ℕ}
    (w χ : ℝ → ℝ) (L ρ : ℝ) (J : Finset ℤ) (hL : 0 < L)
    (hN : Real.exp (ρ*L) ≤ N) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hnz : ∀ a ∈ J, (n:ℤ)+a ≠ 0) :
    simplexFullWeight N n M w χ L J = fullSimplexDivisorWeight n M w χ L J := by
  classical
  unfold simplexFullWeight fullSimplexDivisorWeight
  apply Finset.sum_congr rfl
  intro S hS
  have hsub := Finset.mem_powerset.mp hS
  have htarget : ∀ i : Fin S.card, (n:ℤ) + (S.orderEmbOfFin rfl) i ≠ 0 := by
    intro i
    exact hnz _ (hsub (S.orderEmbOfFin_mem rfl i))
  exact simplexDivisorSum_eq_all_divisors (S.orderEmbOfFin rfl) w χ L ρ hL hN hcut htarget

#print axioms simplexFullWeight_eq_fullDivisorWeight
end PrimeShifts
