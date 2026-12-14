module
public import Goldbach.IntegerPairedCorrelation
public import MomentMixedMarkerCorrelation
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- Two marker factors and two deleted-list weights form one unweighted
four-block integer correlation. -/
theorem integer_marker_pair_correlation {N : ℕ} (P : Finset ℕ) (a : ℤ)
    (target : ℕ → ℕ) (L : ℝ) (G : ℝ → ℝ)
    (S T : Finset ℤ) (A : (Fin S.card → ℕ) → ℝ) (B : (Fin T.card → ℕ) → ℝ)
    (htarget : ∀ n ∈ P, (n:ℤ)+a = (target n:ℤ))
    (hp : ∀ n ∈ P, target n ≠ 0)
    (hGsupport : ∀ d : ℕ, N < d → G (Real.log d / L) = 0) :
    (∑ n ∈ P, (fullPrimeMarker (target n) L G)^2 *
      concreteDivisorSum N n (S.orderEmbOfFin rfl) A *
      concreteDivisorSum N n (T.orderEmbOfFin rfl) B) =
    integerDivisorCorrelation P
      (pairedCorrelationTuples
        (pairedCorrelationTuples (boundedCorrelationTuples 1 N) (boundedCorrelationTuples 1 N))
        (pairedCorrelationTuples (boundedCorrelationTuples S.card N) (boundedCorrelationTuples T.card N)))
      (Fin.append (Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => a))
        (Fin.append (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl)))
      (correlationPairTest
        (correlationPairTest (fun d => G (Real.log (d 0) / L)) (fun d => G (Real.log (d 0) / L)))
        (correlationPairTest A B)) := by
  unfold integerDivisorCorrelation
  apply Finset.sum_congr rfl
  intro n hn
  rw [paired_compatible_coefficient_sum, paired_compatible_coefficient_sum, paired_compatible_coefficient_sum]
  have hmark := full_prime_marker_eq_singleton_correlation (N := N) a L G (hp n hn) (htarget n hn) hGsupport
  simp only [concreteDivisorSum] at hmark ⊢
  rw [← hmark]
  ring

/-- The unweighted marker majorant expands exactly into four-block
integer correlations indexed by the two deleted-list subsets. -/
theorem integer_marker_deleted_square_expansion {N M : ℕ} (P : Finset ℕ)
    (J : Finset ℤ) (a : ℤ) (target : ℕ → ℕ) (w χ : ℝ → ℝ) (L : ℝ) (G : ℝ → ℝ)
    (htarget : ∀ n ∈ P, (n:ℤ)+a = (target n:ℤ))
    (hp : ∀ n ∈ P, target n ≠ 0)
    (hGsupport : ∀ d : ℕ, N < d → G (Real.log d / L) = 0) :
    (∑ n ∈ P, (fullPrimeMarker (target n) L G)^2 *
      (simplexDeletedWeight N n M w χ L J a)^2) =
    ∑ S ∈ (J.erase a).powerset, ∑ T ∈ (J.erase a).powerset,
    integerDivisorCorrelation P
      (pairedCorrelationTuples
        (pairedCorrelationTuples (boundedCorrelationTuples 1 N) (boundedCorrelationTuples 1 N))
        (pairedCorrelationTuples (boundedCorrelationTuples S.card N) (boundedCorrelationTuples T.card N)))
      (Fin.append (Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => a))
        (Fin.append (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl)))
      (correlationPairTest
        (correlationPairTest (fun d => G (Real.log (d 0) / L)) (fun d => G (Real.log (d 0) / L)))
        (correlationPairTest
          (fun d => truncatedCumulativeSimplexTest M w χ L S.card d +
            truncatedCumulativeSimplexTest M w χ L (S.card+1) (Fin.snoc d 1))
          (fun d => truncatedCumulativeSimplexTest M w χ L T.card d +
            truncatedCumulativeSimplexTest M w χ L (T.card+1) (Fin.snoc d 1)))) := by
  classical
  let Q := (J.erase a).powerset
  let f := fun (n : ℕ) (S : Finset ℤ) => concreteDivisorSum N n (S.orderEmbOfFin rfl)
    (fun d => truncatedCumulativeSimplexTest M w χ L S.card d +
      truncatedCumulativeSimplexTest M w χ L (S.card+1) (Fin.snoc d 1))
  calc
    _ = ∑ n ∈ P, (fullPrimeMarker (target n) L G)^2 * (∑ S ∈ Q, f n S)^2 := by
      apply Finset.sum_congr rfl; intro n hn
      dsimp [simplexDeletedWeight,Q,f]
    _ = ∑ S ∈ Q, ∑ T ∈ Q, ∑ n ∈ P,
        (fullPrimeMarker (target n) L G)^2 * (f n S * f n T) :=
      finite_weighted_square_expansion P Q (fun n => (fullPrimeMarker (target n) L G)^2) f
    _ = _ := by
      apply Finset.sum_congr rfl; intro S hS
      apply Finset.sum_congr rfl; intro T hT
      rw [← integer_marker_pair_correlation P a target L G S T _ _ htarget hp hGsupport]
      apply Finset.sum_congr rfl; intro n hn
      dsimp [f]
      ring

#print axioms integer_marker_pair_correlation
#print axioms integer_marker_deleted_square_expansion
end GoldbachEvenClasses
