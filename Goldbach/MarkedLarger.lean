module
public import Goldbach.IntegerMarkedCutoff
public import Goldbach.IntegerFourthLarger
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- The marked deleted-square expansion remains exact at any combined
cutoff at least N⁴. -/
theorem integer_marker_deleted_square_larger_cutoff {N M K : ℕ} (P : Finset ℕ)
    (J : Finset ℤ) (a : ℤ) (target : ℕ → ℕ) (w χ : ℝ → ℝ) (L : ℝ) (G : ℝ → ℝ)
    (htarget : ∀ n ∈ P, (n:ℤ)+a = (target n:ℤ))
    (hp : ∀ n ∈ P, target n ≠ 0)
    (hGsupport : ∀ d : ℕ, N < d → G (Real.log d / L) = 0)
    (ρ : ℝ) (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N) (hNK : N^4 ≤ K)
    (hχ : ∀ x, ρ ≤ |x| → χ x = 0) :
    (∑ n ∈ P, (fullPrimeMarker (target n) L G)^2 *
      (simplexDeletedWeight N n M w χ L J a)^2) =
    ∑ S ∈ (J.erase a).powerset, ∑ T ∈ (J.erase a).powerset,
    integerDivisorCorrelation P (boundedCorrelationTuples ((1+1)+(S.card+T.card)) K)
      (Fin.append (Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => a))
        (Fin.append (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl)))
      (correlationPairTest
        (correlationPairTest (fun d => G (Real.log (d 0) / L)) (fun d => G (Real.log (d 0) / L)))
        (correlationPairTest
          (fun d => truncatedCumulativeSimplexTest M w χ L S.card d +
            truncatedCumulativeSimplexTest M w χ L (S.card+1) (Fin.snoc d 1))
          (fun d => truncatedCumulativeSimplexTest M w χ L T.card d +
            truncatedCumulativeSimplexTest M w χ L (T.card+1) (Fin.snoc d 1)))) := by
  rw [integer_marker_deleted_square_combined_cutoff P J a target w χ L G htarget hp hGsupport ρ hL hN hχ]
  apply Finset.sum_congr rfl; intro S hS
  apply Finset.sum_congr rfl; intro T hT
  apply integer_correlation_eq_larger_cutoff P _ _ hNK
  intro d hd
  have hmarker : ∀ d : Fin 1 → ℕ, N < ∏ i, d i → G (Real.log (d 0) / L) = 0 := by
    intro d hd
    apply hGsupport
    simpa using hd
  have hS' := deleted_simplex_test_product_cutoff M S.card N w χ L ρ hL hN hχ
  have hT' := deleted_simplex_test_product_cutoff M T.card N w χ L ρ hL hN hχ
  have hpair1 := correlation_pair_test_product_support _ _ hmarker hmarker
  have hpair2 := correlation_pair_test_product_support _ _ hS' hT'
  have hpw : N*N*(N*N) = N^4 := by ring
  exact correlation_pair_test_product_support _ _ hpair1 hpair2 d (by simpa only [hpw] using hd)

#print axioms integer_marker_deleted_square_larger_cutoff
end GoldbachEvenClasses
