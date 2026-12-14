module
public import Goldbach.IntegerPairedCorrelation
public import MomentSecondCombined
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- Exact unweighted integer-block square expansion into subset pairs. -/
theorem integer_second_moment_subset_expansion {N M : ℕ}
    (P : Finset ℕ) (J : Finset ℤ) (w χ : ℝ → ℝ) (L ρ : ℝ)
    (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N)
    (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (hnz : ∀ n ∈ P, ∀ a ∈ J, (n:ℤ)+a ≠ 0) :
    (∑ n ∈ P, (fullSimplexDivisorWeight n M w χ L J)^2) =
      ∑ S ∈ J.powerset, ∑ T ∈ J.powerset, ∑ n ∈ P,
        (canonicalConcreteWeight N n (truncatedCumulativeSimplexTest M w χ L) S *
         canonicalConcreteWeight N n (truncatedCumulativeSimplexTest M w χ L) T) := by
  classical
  have hbridge (n : ℕ) (hn : n ∈ P) :
      simplexFullWeight N n M w χ L J = fullSimplexDivisorWeight n M w χ L J :=
    simplexFullWeight_eq_fullDivisorWeight w χ L ρ J hL hN hχ (hnz n hn)
  calc
    (∑ n ∈ P, (fullSimplexDivisorWeight n M w χ L J)^2) =
        ∑ n ∈ P, (simplexFullWeight N n M w χ L J)^2 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [hbridge n hn]
    _ = _ := by
      simpa only [simplexFullWeight, one_mul] using finite_weighted_square_expansion P J.powerset (fun _ => (1:ℝ))
        (fun n S => canonicalConcreteWeight N n (truncatedCumulativeSimplexTest M w χ L) S)

/-- The unweighted square is the sum of actual combined-cutoff integer
correlations, with both support cutoffs discharged. -/
theorem integer_second_moment_eq_combined_correlations {N M : ℕ}
    (P : Finset ℕ) (J : Finset ℤ) (w χ : ℝ → ℝ) (L ρ : ℝ)
    (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N)
    (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (hnz : ∀ n ∈ P, ∀ a ∈ J, (n:ℤ)+a ≠ 0) :
    (∑ n ∈ P, (fullSimplexDivisorWeight n M w χ L J)^2) =
      ∑ S ∈ J.powerset, ∑ T ∈ J.powerset,
        integerDivisorCorrelation P (boundedCorrelationTuples (S.card+T.card) (N*N))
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
  rw [← integer_paired_correlation_eq_combined_cutoff P]
  · rw [integerDivisorCorrelation_paired]
    apply Finset.sum_congr rfl
    intro n hn
    rfl
  · intro d hd
    exact truncatedCumulativeSimplexTest_product_cutoff M S.card N w χ L ρ hL hN hχ d hd
  · intro d hd
    exact truncatedCumulativeSimplexTest_product_cutoff M T.card N w χ L ρ hL hN hχ d hd

#print axioms integer_second_moment_subset_expansion
#print axioms integer_second_moment_eq_combined_correlations
end GoldbachEvenClasses
