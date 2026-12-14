module
public import Goldbach.IntegerSecondCombined
public import Goldbach.IntegerLargerCutoff
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- The unweighted square is the sum of actual combined-cutoff integer
correlations, with both support cutoffs discharged. -/
theorem integer_second_moment_eq_larger_correlations {N K M : ℕ}
    (P : Finset ℕ) (J : Finset ℤ) (w χ : ℝ → ℝ) (L ρ : ℝ)
    (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N) (hNK : N*N ≤ K)
    (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (hnz : ∀ n ∈ P, ∀ a ∈ J, (n:ℤ)+a ≠ 0) :
    (∑ n ∈ P, (fullSimplexDivisorWeight n M w χ L J)^2) =
      ∑ S ∈ J.powerset, ∑ T ∈ J.powerset,
        integerDivisorCorrelation P (boundedCorrelationTuples (S.card+T.card) K)
          (Fin.append (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl))
          (fun z =>
            truncatedCumulativeSimplexTest M w χ L S.card (fun i => z (Fin.castAdd T.card i)) *
            truncatedCumulativeSimplexTest M w χ L T.card (fun i => z (Fin.natAdd S.card i))) := by
  classical
  rw [integer_second_moment_subset_expansion P J w χ L ρ hL hN hχ hnz]
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro T hT
  rw [← integer_paired_correlation_eq_larger_cutoff P _ _ _ _ hNK]
  · rw [integerDivisorCorrelation_paired]
    apply Finset.sum_congr rfl
    intro n hn
    rfl
  · intro d hd
    exact truncatedCumulativeSimplexTest_product_cutoff M S.card N w χ L ρ hL hN hχ d hd
  · intro d hd
    exact truncatedCumulativeSimplexTest_product_cutoff M T.card N w χ L ρ hL hN hχ d hd


#print axioms integer_second_moment_eq_larger_correlations
end GoldbachEvenClasses
