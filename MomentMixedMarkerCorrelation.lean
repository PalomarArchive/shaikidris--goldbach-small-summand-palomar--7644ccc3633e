module
public import MomentMixedMajorant
public import MomentFourthCorrelation
@[expose] public section
namespace PrimeShifts
open Finset

/-- The full prime marker is the one-coordinate concrete divisor sum for
the same signed target. -/
theorem full_prime_marker_eq_singleton_correlation {N n p : ℕ} (a : ℤ) (L : ℝ) (G : ℝ → ℝ)
    (hp : p ≠ 0) (htarget : (n:ℤ)+a = (p:ℤ))
    (hGsupport : ∀ d : ℕ, N < d → G (Real.log d / L) = 0) :
    fullPrimeMarker p L G = concreteDivisorSum N n (fun _ : Fin 1 => a)
      (fun d => G (Real.log (d 0) / L)) := by
  classical
  rw [concreteDivisorSum_eq_all_divisors (fun _ : Fin 1 => a)
    (fun d => G (Real.log (d 0) / L))]
  · unfold fullPrimeMarker allShiftDivisorTuples
    simp only [htarget, Int.natAbs_natCast]
    symm
    apply Finset.sum_bij (fun d _ => d 0)
    · intro d hd
      exact (Fintype.mem_piFinset.mp hd) 0
    · intro d hd e he heq
      funext i
      fin_cases i
      exact heq
    · intro x hx
      refine ⟨fun _ => x, ?_, rfl⟩
      exact Fintype.mem_piFinset.mpr (fun _ => hx)
    · intro d hd
      simp [divisorCoefficient]
  · intro i
    rw [htarget]
    exact_mod_cast hp
  · intro d hd
    apply hGsupport
    simpa using hd

/-- Two copies of a marker and two deleted-list divisor sums form exactly
one four-block correlation, preserving the repeated marked shift. -/
theorem marker_pair_weighted_correlation {N : ℕ} (P : Finset ℕ) (a : ℤ)
    (target : ℕ → ℕ) (L : ℝ) (G : ℝ → ℝ)
    (S T : Finset ℤ) (A : (Fin S.card → ℕ) → ℝ) (B : (Fin T.card → ℕ) → ℝ)
    (htarget : ∀ n ∈ P, (n:ℤ)+a = (target n:ℤ))
    (hp : ∀ n ∈ P, target n ≠ 0)
    (hGsupport : ∀ d : ℕ, N < d → G (Real.log d / L) = 0) :
    (∑ n ∈ P, Real.log n * ((fullPrimeMarker (target n) L G)^2 *
      concreteDivisorSum N n (S.orderEmbOfFin rfl) A *
      concreteDivisorSum N n (T.orderEmbOfFin rfl) B)) =
    divisorCorrelation P
      (pairedCorrelationTuples
        (pairedCorrelationTuples (boundedCorrelationTuples 1 N) (boundedCorrelationTuples 1 N))
        (pairedCorrelationTuples (boundedCorrelationTuples S.card N) (boundedCorrelationTuples T.card N)))
      (Fin.append (Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => a))
        (Fin.append (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl)))
      (correlationPairTest
        (correlationPairTest (fun d => G (Real.log (d 0) / L)) (fun d => G (Real.log (d 0) / L)))
        (correlationPairTest A B)) := by
  rw [divisorCorrelation_four_blocks]
  apply Finset.sum_congr rfl
  intro n hn
  have hmark := full_prime_marker_eq_singleton_correlation (N := N) a L G (hp n hn) (htarget n hn) hGsupport
  simp only [concreteDivisorSum] at hmark ⊢
  rw [← hmark]
  ring

/-- The full deleted-list marker majorant expands exactly into four-block
correlations for every pair of subsets of the reduced list. -/
theorem marker_deleted_square_correlation_expansion {N M : ℕ} (P : Finset ℕ)
    (J : Finset ℤ) (a : ℤ) (target : ℕ → ℕ) (w χ : ℝ → ℝ) (L : ℝ) (G : ℝ → ℝ)
    (htarget : ∀ n ∈ P, (n:ℤ)+a = (target n:ℤ))
    (hp : ∀ n ∈ P, target n ≠ 0)
    (hGsupport : ∀ d : ℕ, N < d → G (Real.log d / L) = 0) :
    (∑ n ∈ P, Real.log n * ((fullPrimeMarker (target n) L G)^2 *
      (simplexDeletedWeight N n M w χ L J a)^2)) =
    ∑ S ∈ (J.erase a).powerset, ∑ T ∈ (J.erase a).powerset,
    divisorCorrelation P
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
    _ = ∑ n ∈ P, (Real.log n * (fullPrimeMarker (target n) L G)^2) *
        (∑ S ∈ Q, f n S)^2 := by
      apply Finset.sum_congr rfl; intro n hn
      dsimp [simplexDeletedWeight,Q,f]
      ring
    _ = ∑ S ∈ Q, ∑ T ∈ Q, ∑ n ∈ P,
        (Real.log n * (fullPrimeMarker (target n) L G)^2) * (f n S * f n T) :=
      finite_weighted_square_expansion P Q (fun n => Real.log n * (fullPrimeMarker (target n) L G)^2) f
    _ = _ := by
      apply Finset.sum_congr rfl; intro S hS
      apply Finset.sum_congr rfl; intro T hT
      rw [← marker_pair_weighted_correlation P a target L G S T _ _ htarget hp hGsupport]
      apply Finset.sum_congr rfl; intro n hn
      dsimp [f]
      ring

#print axioms marker_deleted_square_correlation_expansion
#print axioms marker_pair_weighted_correlation
#print axioms full_prime_marker_eq_singleton_correlation
end PrimeShifts
