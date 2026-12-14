module
public import MomentMixedMarkerCorrelation
public import MomentFourthCutoff
@[expose] public section
namespace PrimeShifts
open Finset

/-- The paired deleted-list test has the same product cutoff as each
underlying cumulative test. -/
theorem deleted_simplex_test_product_cutoff (M j N : ℕ) (w χ : ℝ → ℝ)
    (L ρ : ℝ) (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N)
    (hχ : ∀ x, ρ ≤ |x| → χ x = 0) (d : Fin j → ℕ) (hd : N < ∏ i, d i) :
    truncatedCumulativeSimplexTest M w χ L j d +
      truncatedCumulativeSimplexTest M w χ L (j+1) (Fin.snoc d 1) = 0 := by
  have hprod : (∏ i, Fin.snoc d 1 i) = ∏ i, d i := by
    rw [Fin.prod_univ_castSucc]
    simp
  have h1 := truncatedCumulativeSimplexTest_product_cutoff M j N w χ L ρ hL hN hχ d hd
  have h2 := truncatedCumulativeSimplexTest_product_cutoff M (j+1) N w χ L ρ hL hN hχ (Fin.snoc d 1) (by simpa [hprod] using hd)
  rw [h1,h2]
  ring

/-- The nested four-block mixed correlation may use the full combined N⁴
cutoff, which is the input shape of the uniform Fourier theorem. -/
theorem mixed_four_correlation_eq_combined {N : ℕ} (P : Finset ℕ) (a : ℤ)
    (S T : Finset ℤ) (A : (Fin S.card → ℕ) → ℝ) (B : (Fin T.card → ℕ) → ℝ)
    (L : ℝ) (G : ℝ → ℝ)
    (hG : ∀ d : ℕ, N < d → G (Real.log d / L) = 0)
    (hA : ∀ d, N < ∏ i, d i → A d = 0)
    (hB : ∀ d, N < ∏ i, d i → B d = 0) :
    divisorCorrelation P
      (pairedCorrelationTuples
        (pairedCorrelationTuples (boundedCorrelationTuples 1 N) (boundedCorrelationTuples 1 N))
        (pairedCorrelationTuples (boundedCorrelationTuples S.card N) (boundedCorrelationTuples T.card N)))
      (Fin.append (Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => a))
        (Fin.append (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl)))
      (correlationPairTest (correlationPairTest (fun d => G (Real.log (d 0) / L))
        (fun d => G (Real.log (d 0) / L))) (correlationPairTest A B)) =
    divisorCorrelation P (boundedCorrelationTuples ((1+1)+(S.card+T.card)) (N^4))
      (Fin.append (Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => a))
        (Fin.append (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl)))
      (correlationPairTest (correlationPairTest (fun d => G (Real.log (d 0) / L))
        (fun d => G (Real.log (d 0) / L))) (correlationPairTest A B)) := by
  unfold divisorCorrelation
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
  apply four_coefficient_sum_eq_combined
  · intro d hd
    apply hG
    simpa using hd
  · intro d hd
    apply hG
    simpa using hd
  · exact hA
  · exact hB

theorem marker_deleted_square_combined_cutoff {N M : ℕ} (P : Finset ℕ)
    (J : Finset ℤ) (a : ℤ) (target : ℕ → ℕ) (w χ : ℝ → ℝ) (L : ℝ) (G : ℝ → ℝ)
    (htarget : ∀ n ∈ P, (n:ℤ)+a = (target n:ℤ))
    (hp : ∀ n ∈ P, target n ≠ 0)
    (hGsupport : ∀ d : ℕ, N < d → G (Real.log d / L) = 0)
    (ρ : ℝ) (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N) (hχ : ∀ x, ρ ≤ |x| → χ x = 0) :
    (∑ n ∈ P, Real.log n * ((fullPrimeMarker (target n) L G)^2 *
      (simplexDeletedWeight N n M w χ L J a)^2)) =
    ∑ S ∈ (J.erase a).powerset, ∑ T ∈ (J.erase a).powerset,
    divisorCorrelation P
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
  rw [marker_deleted_square_correlation_expansion P J a target w χ L G htarget hp hGsupport]
  apply Finset.sum_congr rfl; intro S hS
  apply Finset.sum_congr rfl; intro T hT
  apply mixed_four_correlation_eq_combined P a S T _ _ L G hGsupport
  · intro d hd
    exact deleted_simplex_test_product_cutoff M S.card N w χ L ρ hL hN hχ d hd
  · intro d hd
    exact deleted_simplex_test_product_cutoff M T.card N w χ L ρ hL hN hχ d hd

#print axioms marker_deleted_square_combined_cutoff
#print axioms mixed_four_correlation_eq_combined
#print axioms deleted_simplex_test_product_cutoff
end PrimeShifts
