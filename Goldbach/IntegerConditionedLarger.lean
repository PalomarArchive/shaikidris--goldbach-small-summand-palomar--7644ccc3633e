module
public import Goldbach.IntegerSecondLarger
public import Goldbach.IntegerConditionedRestriction
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- The actual second moment on a good source class is exactly a sum of
primorial-coprime correlations, as required by the (A.9) estimate. -/
theorem integer_conditioned_second_moment_larger_cutoff {N K M : ℕ}
    (P : Finset ℕ) (J : Finset ℤ) (w χ : ℝ → ℝ) (L ρ : ℝ) (W b : ℕ)
    (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N) (hNK : N*N ≤ K)
    (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (hgood : ∀ a ∈ J, shiftGoodInClass W b a)
    (hnz : ∀ n ∈ P.filter (fun n => n % W = b), ∀ a ∈ J, (n:ℤ)+a ≠ 0) :
    (∑ n ∈ P.filter (fun n => n % W = b),
      (fullSimplexDivisorWeight n M w χ L J)^2) =
      ∑ S ∈ J.powerset, ∑ T ∈ J.powerset,
        integerDivisorCorrelation (P.filter (fun n => n % W = b))
          ((boundedCorrelationTuples (S.card+T.card) K).filter
            (fun d => ∀ i, (d i).Coprime W))
          (Fin.append (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl))
          (fun z => truncatedCumulativeSimplexTest M w χ L S.card
              (fun i => z (Fin.castAdd T.card i)) *
            truncatedCumulativeSimplexTest M w χ L T.card
              (fun i => z (Fin.natAdd S.card i))) := by
  classical
  rw [integer_second_moment_eq_larger_correlations (P.filter (fun n => n % W = b))
    J w χ L ρ hL hN hNK hχ hnz]
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro T hT
  apply integer_conditioned_correlation_restrict_coprime
  intro i
  have hi : (Fin.append (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl)) i ∈
      shiftValues (Fin.append (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl)) := by
    simp only [shiftValues, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨i,rfl⟩
  rw [paired_shiftValues_eq_union S T rfl rfl] at hi
  rcases Finset.mem_union.mp hi with hi | hi
  · exact hgood _ (Finset.mem_powerset.mp hS hi)
  · exact hgood _ (Finset.mem_powerset.mp hT hi)


#print axioms integer_conditioned_second_moment_larger_cutoff
end GoldbachEvenClasses
