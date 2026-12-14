module
public import Goldbach.IntegerFourthExpansion
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- A product-supported test gives the same integer correlation after its
tuple cutoff is enlarged. -/
theorem integer_correlation_eq_larger_cutoff {m N K : ℕ}
    (P : Finset ℕ) (h : Fin m → ℤ) (F : (Fin m → ℕ) → ℝ)
    (hNK : N ≤ K) (hF : ∀ d, N < ∏ i, d i → F d = 0) :
    integerDivisorCorrelation P (boundedCorrelationTuples m N) h F =
      integerDivisorCorrelation P (boundedCorrelationTuples m K) h F := by
  classical
  unfold integerDivisorCorrelation
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_subset
  · intro d hd
    obtain ⟨hmem,hcompat⟩ := Finset.mem_filter.mp hd
    obtain ⟨hsf,hprod⟩ := (mem_bounded_correlation_iff d).mp hmem
    exact Finset.mem_filter.mpr ⟨(mem_bounded_correlation_iff d).mpr ⟨hsf,hprod.trans hNK⟩,hcompat⟩
  · intro d hd hnot
    obtain ⟨hmem,hcompat⟩ := Finset.mem_filter.mp hd
    obtain ⟨hsf,_⟩ := (mem_bounded_correlation_iff d).mp hmem
    have hp : N < ∏ i, d i := by
      apply lt_of_not_ge
      intro hle
      exact hnot (Finset.mem_filter.mpr ⟨(mem_bounded_correlation_iff d).mpr ⟨hsf,hle⟩,hcompat⟩)
    simp [divisorCoefficient,hF d hp]

/-- The actual unweighted fourth moment is unchanged when its combined
correlation cutoff is enlarged beyond N⁴. -/
theorem integer_fourth_moment_eq_larger_correlations {N M K : ℕ}
    (P : Finset ℕ) (J : Finset ℤ) (w χ : ℝ → ℝ) (L ρ : ℝ)
    (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N) (hNK : N^4 ≤ K)
    (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (hnz : ∀ n ∈ P, ∀ a ∈ J, (n:ℤ)+a ≠ 0) :
    (∑ n ∈ P, (fullSimplexDivisorWeight n M w χ L J)^4) =
      ∑ S ∈ J.powerset, ∑ T ∈ J.powerset, ∑ U ∈ J.powerset, ∑ V ∈ J.powerset,
        integerDivisorCorrelation P (boundedCorrelationTuples ((S.card+T.card)+(U.card+V.card)) K)
          (Fin.append (Fin.append (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl))
            (Fin.append (U.orderEmbOfFin rfl) (V.orderEmbOfFin rfl)))
          (correlationPairTest
            (correlationPairTest (truncatedCumulativeSimplexTest M w χ L S.card)
              (truncatedCumulativeSimplexTest M w χ L T.card))
            (correlationPairTest (truncatedCumulativeSimplexTest M w χ L U.card)
              (truncatedCumulativeSimplexTest M w χ L V.card))) := by
  classical
  rw [integer_fourth_moment_eq_combined_correlations P J w χ L ρ hL hN hχ hnz]
  apply Finset.sum_congr rfl; intro S hS
  apply Finset.sum_congr rfl; intro T hT
  apply Finset.sum_congr rfl; intro U hU
  apply Finset.sum_congr rfl; intro V hV
  apply integer_correlation_eq_larger_cutoff P _ _ hNK
  intro d hd
  have hS' := truncatedCumulativeSimplexTest_product_cutoff M S.card N w χ L ρ hL hN hχ
  have hT' := truncatedCumulativeSimplexTest_product_cutoff M T.card N w χ L ρ hL hN hχ
  have hU' := truncatedCumulativeSimplexTest_product_cutoff M U.card N w χ L ρ hL hN hχ
  have hV' := truncatedCumulativeSimplexTest_product_cutoff M V.card N w χ L ρ hL hN hχ
  have hpair1 := correlation_pair_test_product_support _ _ hS' hT'
  have hpair2 := correlation_pair_test_product_support _ _ hU' hV'
  have hpw : N*N*(N*N) = N^4 := by ring
  have hp := correlation_pair_test_product_support _ _ hpair1 hpair2 d (by simpa only [hpw] using hd)
  exact hp

#print axioms integer_correlation_eq_larger_cutoff
#print axioms integer_fourth_moment_eq_larger_correlations
end GoldbachEvenClasses
