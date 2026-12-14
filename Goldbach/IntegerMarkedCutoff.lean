module
public import Goldbach.IntegerMarkedExpansion
public import MomentMixedCombinedCutoff
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- The nested four-block mixed correlation may use the full combined N⁴
cutoff, which is the input shape of the uniform Fourier theorem. -/
theorem integer_mixed_four_correlation_eq_combined {N : ℕ} (P : Finset ℕ) (a : ℤ)
    (S T : Finset ℤ) (A : (Fin S.card → ℕ) → ℝ) (B : (Fin T.card → ℕ) → ℝ)
    (L : ℝ) (G : ℝ → ℝ)
    (hG : ∀ d : ℕ, N < d → G (Real.log d / L) = 0)
    (hA : ∀ d, N < ∏ i, d i → A d = 0)
    (hB : ∀ d, N < ∏ i, d i → B d = 0) :
    integerDivisorCorrelation P
      (pairedCorrelationTuples
        (pairedCorrelationTuples (boundedCorrelationTuples 1 N) (boundedCorrelationTuples 1 N))
        (pairedCorrelationTuples (boundedCorrelationTuples S.card N) (boundedCorrelationTuples T.card N)))
      (Fin.append (Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => a))
        (Fin.append (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl)))
      (correlationPairTest (correlationPairTest (fun d => G (Real.log (d 0) / L))
        (fun d => G (Real.log (d 0) / L))) (correlationPairTest A B)) =
    integerDivisorCorrelation P (boundedCorrelationTuples ((1+1)+(S.card+T.card)) (N^4))
      (Fin.append (Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => a))
        (Fin.append (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl)))
      (correlationPairTest (correlationPairTest (fun d => G (Real.log (d 0) / L))
        (fun d => G (Real.log (d 0) / L))) (correlationPairTest A B)) := by
  unfold integerDivisorCorrelation
  apply Finset.sum_congr rfl
  intro n hn
  apply four_coefficient_sum_eq_combined
  · intro d hd
    apply hG
    simpa using hd
  · intro d hd
    apply hG
    simpa using hd
  · exact hA
  · exact hB

theorem integer_marker_deleted_square_combined_cutoff {N M : ℕ} (P : Finset ℕ)
    (J : Finset ℤ) (a : ℤ) (target : ℕ → ℕ) (w χ : ℝ → ℝ) (L : ℝ) (G : ℝ → ℝ)
    (htarget : ∀ n ∈ P, (n:ℤ)+a = (target n:ℤ))
    (hp : ∀ n ∈ P, target n ≠ 0)
    (hGsupport : ∀ d : ℕ, N < d → G (Real.log d / L) = 0)
    (ρ : ℝ) (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N) (hχ : ∀ x, ρ ≤ |x| → χ x = 0) :
    (∑ n ∈ P, (fullPrimeMarker (target n) L G)^2 *
      (simplexDeletedWeight N n M w χ L J a)^2) =
    ∑ S ∈ (J.erase a).powerset, ∑ T ∈ (J.erase a).powerset,
    integerDivisorCorrelation P
      (boundedCorrelationTuples ((1+1)+(S.card+T.card)) (N^4))
      (Fin.append (Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => a))
        (Fin.append (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl)))
      (correlationPairTest
        (correlationPairTest (fun d => G (Real.log (d 0) / L)) (fun d => G (Real.log (d 0) / L)))
        (correlationPairTest
          (fun d => truncatedCumulativeSimplexTest M w χ L S.card d +
            truncatedCumulativeSimplexTest M w χ L (S.card+1) (Fin.snoc d 1))
          (fun d => truncatedCumulativeSimplexTest M w χ L T.card d +
            truncatedCumulativeSimplexTest M w χ L (T.card+1) (Fin.snoc d 1)))) := by
  rw [integer_marker_deleted_square_expansion P J a target w χ L G htarget hp hGsupport]
  apply Finset.sum_congr rfl; intro S hS
  apply Finset.sum_congr rfl; intro T hT
  apply integer_mixed_four_correlation_eq_combined P a S T _ _ L G hGsupport
  · intro d hd
    exact deleted_simplex_test_product_cutoff M S.card N w χ L ρ hL hN hχ d hd
  · intro d hd
    exact deleted_simplex_test_product_cutoff M T.card N w χ L ρ hL hN hχ d hd

#print axioms integer_marker_deleted_square_combined_cutoff
#print axioms integer_mixed_four_correlation_eq_combined

end GoldbachEvenClasses
