module
public import Goldbach.IntegerConditionedRestriction
public import Goldbach.PairedPointBound
public import MomentConditionedDimensions
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- On a good class, the actual normalized integer correlation is equal to
the corresponding correlation on the class-filtered block. -/
theorem integer_fixed_eq_source_class (M j k : ℕ) (w χ : ℝ → ℝ)
    (σ θ L : ℝ) (b : ℕ) (J S T : Finset ℤ) (hS : S ⊆ J) (hT : T ⊆ J)
    (hgood : ∀ a ∈ J, shiftGoodInClass (primorial (smallRadiusCutoff L)) b a) :
    integerFixedPairedCorrelation M j k w χ σ θ L b S T =
      if hs : S.card = j then if ht : T.card = k then
        let W := primorial (smallRadiusCutoff L)
        let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter (fun n => n % W = b)
        integerDivisorCorrelation P (boundedCorrelationTuples (j+k) ⌈Real.exp (σ*L)⌉₊)
          (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht))
          (fun d => truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd k i)) *
            truncatedCumulativeSimplexTest M w χ L k (fun i => d (Fin.natAdd j i))) / (P.card:ℝ)
      else 0 else 0 := by
  classical
  by_cases hs : S.card = j
  · by_cases ht : T.card = k
    · simp only [integerFixedPairedCorrelation, dite_eq_left hs, dite_eq_left ht]
      apply congrArg (fun x : ℝ => x / (((Finset.Ioc ⌈Real.exp L⌉₊
        (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
          (fun n => n % primorial (smallRadiusCutoff L) = b)).card:ℝ))
      symm
      apply integer_conditioned_correlation_restrict_coprime
      intro i
      have hi : (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i ∈
          shiftValues (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) := by
        simp only [shiftValues, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨i,rfl⟩
      rw [paired_shiftValues_eq_union S T hs ht] at hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact hgood _ (hS hi)
      · exact hgood _ (hT hi)
    · simp [integerFixedPairedCorrelation, hs, ht]
  · simp [integerFixedPairedCorrelation, hs]


/-- A paired integer correlation vanishes if either test dimension is above
its truncation cutoff. -/
theorem integer_fixed_above_cutoff (M j k : ℕ) (w χ : ℝ → ℝ)
    (σ θ L : ℝ) (b : ℕ) (S T : Finset ℤ) (h : M < j ∨ M < k) :
    integerFixedPairedCorrelation M j k w χ σ θ L b S T = 0 := by
  classical
  by_cases hs : S.card = j
  · by_cases ht : T.card = k
    · rcases h with hj | hk
      · simp [integerFixedPairedCorrelation, hs, ht, divisorCoefficient,
          truncatedCumulativeSimplexTest, Nat.not_le_of_gt hj]
      · simp [integerFixedPairedCorrelation, hs, ht, divisorCoefficient,
          truncatedCumulativeSimplexTest, Nat.not_le_of_gt hk]
    · simp [integerFixedPairedCorrelation, hs, ht]
  · simp [integerFixedPairedCorrelation, hs]

#print axioms integer_fixed_above_cutoff

#print axioms integer_fixed_eq_source_class
end GoldbachEvenClasses
