module
public import Goldbach.IntegerPairedCorrelation
public import MomentFourthCutoff
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- Exact fourth power of the actual unweighted integer divisor weight. -/
theorem integer_fourth_moment_subset_expansion {N M : ℕ}
    (P : Finset ℕ) (J : Finset ℤ) (w χ : ℝ → ℝ) (L ρ : ℝ)
    (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N)
    (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (hnz : ∀ n ∈ P, ∀ a ∈ J, (n:ℤ)+a ≠ 0) :
    (∑ n ∈ P, (fullSimplexDivisorWeight n M w χ L J)^4) =
      ∑ S ∈ J.powerset, ∑ T ∈ J.powerset, ∑ U ∈ J.powerset, ∑ V ∈ J.powerset,
        ∑ n ∈ P,
          (canonicalConcreteWeight N n (truncatedCumulativeSimplexTest M w χ L) S *
           canonicalConcreteWeight N n (truncatedCumulativeSimplexTest M w χ L) T *
           canonicalConcreteWeight N n (truncatedCumulativeSimplexTest M w χ L) U *
           canonicalConcreteWeight N n (truncatedCumulativeSimplexTest M w χ L) V) := by
  classical
  have hbridge (n : ℕ) (hn : n ∈ P) :
      simplexFullWeight N n M w χ L J = fullSimplexDivisorWeight n M w χ L J :=
    simplexFullWeight_eq_fullDivisorWeight w χ L ρ J hL hN hχ (hnz n hn)
  calc
    _ = ∑ n ∈ P, (simplexFullWeight N n M w χ L J)^4 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [hbridge n hn]
    _ = _ := by
      simpa only [simplexFullWeight, one_mul] using finite_weighted_fourth_expansion P J.powerset (fun _ => (1:ℝ))
        (fun n S => canonicalConcreteWeight N n (truncatedCumulativeSimplexTest M w χ L) S)

/-- The unweighted fourth moment is the exact sum of four-block divisor
correlations with common combined cutoff N⁴. -/
theorem integer_fourth_moment_eq_combined_correlations {N M : ℕ}
    (P : Finset ℕ) (J : Finset ℤ) (w χ : ℝ → ℝ) (L ρ : ℝ)
    (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N)
    (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (hnz : ∀ n ∈ P, ∀ a ∈ J, (n:ℤ)+a ≠ 0) :
    (∑ n ∈ P, (fullSimplexDivisorWeight n M w χ L J)^4) =
      ∑ S ∈ J.powerset, ∑ T ∈ J.powerset, ∑ U ∈ J.powerset, ∑ V ∈ J.powerset,
        integerDivisorCorrelation P (boundedCorrelationTuples ((S.card+T.card)+(U.card+V.card)) (N^4))
          (Fin.append (Fin.append (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl))
            (Fin.append (U.orderEmbOfFin rfl) (V.orderEmbOfFin rfl)))
          (correlationPairTest
            (correlationPairTest (truncatedCumulativeSimplexTest M w χ L S.card)
              (truncatedCumulativeSimplexTest M w χ L T.card))
            (correlationPairTest (truncatedCumulativeSimplexTest M w χ L U.card)
              (truncatedCumulativeSimplexTest M w χ L V.card))) := by
  classical
  rw [integer_fourth_moment_subset_expansion P J w χ L ρ hL hN hχ hnz]
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro T hT
  apply Finset.sum_congr rfl
  intro U hU
  apply Finset.sum_congr rfl
  intro V hV
  unfold integerDivisorCorrelation
  apply Finset.sum_congr rfl
  intro n hn
  rw [← four_coefficient_sum_eq_combined]
  · rw [paired_compatible_coefficient_sum, paired_compatible_coefficient_sum, paired_compatible_coefficient_sum]
    simp only [canonicalConcreteWeight, concreteDivisorSum]
    ring
  all_goals intro d hd
  all_goals exact truncatedCumulativeSimplexTest_product_cutoff M _ N w χ L ρ hL hN hχ d hd

#print axioms integer_fourth_moment_subset_expansion
#print axioms integer_fourth_moment_eq_combined_correlations
end GoldbachEvenClasses
