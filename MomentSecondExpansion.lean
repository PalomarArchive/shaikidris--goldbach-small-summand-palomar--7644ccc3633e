module
public import MomentSmoothMarker
@[expose] public section
namespace PrimeShifts
open Finset

/-- Exact finite weighted square expansion, with the source sum moved inside
both subset sums. -/
theorem finite_weighted_square_expansion {α β : Type*} (P : Finset α) (Q : Finset β)
    (w : α → ℝ) (f : α → β → ℝ) :
    (∑ n ∈ P, w n * (∑ S ∈ Q, f n S)^2) =
      ∑ S ∈ Q, ∑ T ∈ Q, ∑ n ∈ P, w n * (f n S * f n T) := by
  classical
  calc
    (∑ n ∈ P, w n * (∑ S ∈ Q, f n S)^2) =
        ∑ n ∈ P, ∑ S ∈ Q, ∑ T ∈ Q, w n * (f n S * f n T) := by
      apply Finset.sum_congr rfl
      intro n hn
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S hS
      rw [Finset.sum_comm]

/-- The concrete second moment of the full signed-target divisor weight is
exactly the sum of pairwise bounded divisor-weight correlations. -/
theorem log_second_moment_subset_expansion {N M : ℕ}
    (P : Finset ℕ) (J : Finset ℤ) (w χ : ℝ → ℝ) (L ρ : ℝ)
    (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N)
    (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (hnz : ∀ n ∈ P, ∀ a ∈ J, (n:ℤ)+a ≠ 0) :
    (∑ n ∈ P, Real.log n * (fullSimplexDivisorWeight n M w χ L J)^2) =
      ∑ S ∈ J.powerset, ∑ T ∈ J.powerset, ∑ n ∈ P, Real.log n *
        (canonicalConcreteWeight N n (truncatedCumulativeSimplexTest M w χ L) S *
         canonicalConcreteWeight N n (truncatedCumulativeSimplexTest M w χ L) T) := by
  classical
  have hbridge (n : ℕ) (hn : n ∈ P) :
      simplexFullWeight N n M w χ L J = fullSimplexDivisorWeight n M w χ L J :=
    simplexFullWeight_eq_fullDivisorWeight w χ L ρ J hL hN hχ (hnz n hn)
  calc
    (∑ n ∈ P, Real.log n * (fullSimplexDivisorWeight n M w χ L J)^2) =
        ∑ n ∈ P, Real.log n * (simplexFullWeight N n M w χ L J)^2 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [hbridge n hn]
    _ = _ := by
      exact finite_weighted_square_expansion P J.powerset (fun n => Real.log n)
        (fun n S => canonicalConcreteWeight N n (truncatedCumulativeSimplexTest M w χ L) S)

/-- Every pairwise term in the expansion is the exact double sum over its
bounded compatible divisor tuples. -/
theorem canonical_weight_product_divisor_expansion {N n M : ℕ} (S T : Finset ℤ)
    (w χ : ℝ → ℝ) (L : ℝ) :
    canonicalConcreteWeight N n (truncatedCumulativeSimplexTest M w χ L) S *
      canonicalConcreteWeight N n (truncatedCumulativeSimplexTest M w χ L) T =
    ∑ d ∈ (boundedCorrelationTuples S.card N).filter
        (correlationCompatible (S.orderEmbOfFin rfl) · n),
      ∑ e ∈ (boundedCorrelationTuples T.card N).filter
        (correlationCompatible (T.orderEmbOfFin rfl) · n),
        divisorCoefficient (truncatedCumulativeSimplexTest M w χ L S.card) d *
          divisorCoefficient (truncatedCumulativeSimplexTest M w χ L T.card) e := by
  simp only [canonicalConcreteWeight, concreteDivisorSum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

#print axioms finite_weighted_square_expansion
#print axioms log_second_moment_subset_expansion
#print axioms canonical_weight_product_divisor_expansion
end PrimeShifts
