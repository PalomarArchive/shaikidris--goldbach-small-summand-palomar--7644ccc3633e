module
public import MomentPairCorrelation
@[expose] public section
namespace PrimeShifts
open Finset

/-- The actual log-weighted second moment is exactly the sum of the existing
prime-source correlations for all ordered pairs of shift subsets. -/
theorem log_second_moment_eq_correlations {N M : ℕ}
    (P : Finset ℕ) (J : Finset ℤ) (w χ : ℝ → ℝ) (L ρ : ℝ)
    (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N)
    (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (hnz : ∀ n ∈ P, ∀ a ∈ J, (n:ℤ)+a ≠ 0) :
    (∑ n ∈ P, Real.log n * (fullSimplexDivisorWeight n M w χ L J)^2) =
      ∑ S ∈ J.powerset, ∑ T ∈ J.powerset,
        divisorCorrelation P
          (pairedCorrelationTuples (boundedCorrelationTuples S.card N)
            (boundedCorrelationTuples T.card N))
          (Fin.append (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl))
          (fun z =>
            truncatedCumulativeSimplexTest M w χ L S.card
              (fun i => z (Fin.castAdd T.card i)) *
            truncatedCumulativeSimplexTest M w χ L T.card
              (fun i => z (Fin.natAdd S.card i))) := by
  classical
  rw [log_second_moment_subset_expansion P J w χ L ρ hL hN hχ hnz]
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro T hT
  rw [divisorCorrelation_paired]
  apply Finset.sum_congr rfl
  intro n hn
  rfl

#print axioms log_second_moment_eq_correlations
end PrimeShifts
