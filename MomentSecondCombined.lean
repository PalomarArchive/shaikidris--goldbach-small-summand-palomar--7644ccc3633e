module
public import MomentPairSupport
@[expose] public section
namespace PrimeShifts
open Finset

/-- The actual Z² moment is a sum of standard combined-cutoff correlations,
with both block-support conditions discharged from the simplex cutoff. -/
theorem log_second_moment_eq_combined_correlations {N M : ℕ}
    (P : Finset ℕ) (J : Finset ℤ) (w χ : ℝ → ℝ) (L ρ : ℝ)
    (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N)
    (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (hnz : ∀ n ∈ P, ∀ a ∈ J, (n:ℤ)+a ≠ 0) :
    (∑ n ∈ P, Real.log n * (fullSimplexDivisorWeight n M w χ L J)^2) =
      ∑ S ∈ J.powerset, ∑ T ∈ J.powerset,
        divisorCorrelation P (boundedCorrelationTuples (S.card+T.card) (N*N))
          (Fin.append (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl))
          (fun z =>
            truncatedCumulativeSimplexTest M w χ L S.card
              (fun i => z (Fin.castAdd T.card i)) *
            truncatedCumulativeSimplexTest M w χ L T.card
              (fun i => z (Fin.natAdd S.card i))) := by
  classical
  rw [log_second_moment_eq_correlations P J w χ L ρ hL hN hχ hnz]
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro T hT
  apply paired_correlation_eq_combined_cutoff P
  · intro d hd
    exact truncatedCumulativeSimplexTest_product_cutoff M S.card N w χ L ρ hL hN hχ d hd
  · intro d hd
    exact truncatedCumulativeSimplexTest_product_cutoff M T.card N w χ L ρ hL hN hχ d hd

#print axioms log_second_moment_eq_combined_correlations
end PrimeShifts
