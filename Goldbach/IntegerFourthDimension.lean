module
public import Goldbach.IntegerFourthLarger
public import MomentFourthPartition
public import MomentFourthAssembly
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- Normalized unweighted integer four-block correlation. -/
noncomputable def integerFourDimensionCorrelation (M j k l m : ℕ) (w χ : ℝ → ℝ)
    (L : ℝ) (K : ℕ) (P : Finset ℕ) (Y : ℝ)
    (p : (Finset ℤ × Finset ℤ) × (Finset ℤ × Finset ℤ)) : ℝ :=
  integerDivisorCorrelation P (boundedCorrelationTuples ((j+k)+(l+m)) K) (fourDimensionShift j k l m p)
    (correlationPairTest
      (correlationPairTest (truncatedCumulativeSimplexTest M w χ L j) (truncatedCumulativeSimplexTest M w χ L k))
      (correlationPairTest (truncatedCumulativeSimplexTest M w χ L l) (truncatedCumulativeSimplexTest M w χ L m))) / Y

/-- If one of the four blocks exceeds the truncation, its correlation vanishes. -/
theorem integer_four_dimension_correlation_above_cutoff (M : ℕ) (w χ : ℝ → ℝ)
    (L : ℝ) (N : ℕ) (P : Finset ℕ) (Y : ℝ)
    (S T U V : Finset ℤ) (h : M < S.card ∨ M < T.card ∨ M < U.card ∨ M < V.card) :
    integerFourDimensionCorrelation M S.card T.card U.card V.card w χ L N P Y ((S,T),(U,V)) = 0 := by
  classical
  rcases h with h | h | h | h <;>
    simp [integerFourDimensionCorrelation, integerDivisorCorrelation, divisorCoefficient,
      correlationPairTest, truncatedCumulativeSimplexTest, Nat.not_le_of_gt h]

/-- The actual normalized fourth moment partitions into the analytic fixed-dimension families. -/
theorem integer_fourth_moment_by_dimension {N M K : ℕ}
    (P : Finset ℕ) (J : Finset ℤ) (w χ : ℝ → ℝ) (L ρ Y : ℝ)
    (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N) (hNK : N^4 ≤ K)
    (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (hnz : ∀ n ∈ P, ∀ a ∈ J, (n:ℤ)+a ≠ 0) :
    (∑ n ∈ P, (fullSimplexDivisorWeight n M w χ L J)^4) / Y =
      ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
      ∑ l ∈ Finset.range (M+1), ∑ m ∈ Finset.range (M+1),
      ∑ p ∈ fourDimensionFamily J j k l m,
        integerFourDimensionCorrelation M j k l m w χ L K P Y p := by
  classical
  rw [integer_fourth_moment_eq_larger_correlations P J w χ L ρ hL hN hNK hχ hnz]
  simp_rw [Finset.sum_div]
  let f : Finset ℤ → Finset ℤ → Finset ℤ → Finset ℤ → ℝ := fun S T U V =>
    integerFourDimensionCorrelation M S.card T.card U.card V.card w χ L K P Y ((S,T),(U,V))
  have hraw : (∑ S ∈ J.powerset, ∑ T ∈ J.powerset, ∑ U ∈ J.powerset, ∑ V ∈ J.powerset,
        integerDivisorCorrelation P (boundedCorrelationTuples ((S.card+T.card)+(U.card+V.card)) K)
          (Fin.append (Fin.append (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl))
            (Fin.append (U.orderEmbOfFin rfl) (V.orderEmbOfFin rfl)))
          (correlationPairTest
            (correlationPairTest (truncatedCumulativeSimplexTest M w χ L S.card)
              (truncatedCumulativeSimplexTest M w χ L T.card))
            (correlationPairTest (truncatedCumulativeSimplexTest M w χ L U.card)
              (truncatedCumulativeSimplexTest M w χ L V.card))) / Y) =
      ∑ S ∈ J.powerset, ∑ T ∈ J.powerset, ∑ U ∈ J.powerset, ∑ V ∈ J.powerset, f S T U V := by
    simp [f, integerFourDimensionCorrelation, fourDimensionShift]
  rw [hraw]
  let A := J.powerset.filter (fun S => S.card ≤ M)
  have hA : A ⊆ J.powerset := Finset.filter_subset _ _
  have hcard : ∀ S ∈ A, S.card ≤ M := fun S hS => (Finset.mem_filter.mp hS).2
  have hout : ∀ S ∈ J.powerset, S ∉ A → M < S.card := by
    intro S hS hnot
    have : ¬ S.card ≤ M := fun hh => hnot (Finset.mem_filter.mpr ⟨hS,hh⟩)
    omega
  have hrestrict : (∑ S ∈ A, ∑ T ∈ A, ∑ U ∈ A, ∑ V ∈ A, f S T U V) =
      ∑ S ∈ J.powerset, ∑ T ∈ J.powerset, ∑ U ∈ J.powerset, ∑ V ∈ J.powerset, f S T U V := by
    calc
      _ = ∑ S ∈ A, ∑ T ∈ A, ∑ U ∈ A, ∑ V ∈ J.powerset, f S T U V := by
        apply Finset.sum_congr rfl; intro S _
        apply Finset.sum_congr rfl; intro T _
        apply Finset.sum_congr rfl; intro U _
        apply Finset.sum_subset hA; intro V hV hn
        exact integer_four_dimension_correlation_above_cutoff M w χ L K P Y S T U V (Or.inr (Or.inr (Or.inr (hout V hV hn))))
      _ = ∑ S ∈ A, ∑ T ∈ A, ∑ U ∈ J.powerset, ∑ V ∈ J.powerset, f S T U V := by
        apply Finset.sum_congr rfl; intro S _
        apply Finset.sum_congr rfl; intro T _
        apply Finset.sum_subset hA; intro U hU hn
        apply Finset.sum_eq_zero; intro V _
        exact integer_four_dimension_correlation_above_cutoff M w χ L K P Y S T U V (Or.inr (Or.inr (Or.inl (hout U hU hn))))
      _ = ∑ S ∈ A, ∑ T ∈ J.powerset, ∑ U ∈ J.powerset, ∑ V ∈ J.powerset, f S T U V := by
        apply Finset.sum_congr rfl; intro S _
        apply Finset.sum_subset hA; intro T hT hn
        apply Finset.sum_eq_zero; intro U _
        apply Finset.sum_eq_zero; intro V _
        exact integer_four_dimension_correlation_above_cutoff M w χ L K P Y S T U V (Or.inr (Or.inl (hout T hT hn)))
      _ = _ := by
        apply Finset.sum_subset hA; intro S hS hn
        apply Finset.sum_eq_zero; intro T _
        apply Finset.sum_eq_zero; intro U _
        apply Finset.sum_eq_zero; intro V _
        exact integer_four_dimension_correlation_above_cutoff M w χ L K P Y S T U V (Or.inl (hout S hS hn))
  rw [← hrestrict, subset_four_sum_by_dimension A M hcard f]
  have hfilter : ∀ j ≤ M, A.filter (fun S => S.card = j) = J.powerset.filter (fun S => S.card = j) := by
    intro j hj
    ext S
    simp only [A, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hS,_⟩,heq⟩; exact ⟨hS,heq⟩
    · rintro ⟨hS,heq⟩; exact ⟨⟨hS,by omega⟩,heq⟩
  apply Finset.sum_congr rfl; intro j hj
  apply Finset.sum_congr rfl; intro k hk
  apply Finset.sum_congr rfl; intro l hl
  apply Finset.sum_congr rfl; intro m hm
  rw [hfilter j (by simpa using hj), hfilter k (by simpa using hk),
      hfilter l (by simpa using hl), hfilter m (by simpa using hm), four_dimension_family_sum]
  apply Finset.sum_congr rfl; intro S hS
  apply Finset.sum_congr rfl; intro T hT
  apply Finset.sum_congr rfl; intro U hU
  apply Finset.sum_congr rfl; intro V hV
  have hs := (Finset.mem_filter.mp hS).2
  have ht := (Finset.mem_filter.mp hT).2
  have hu := (Finset.mem_filter.mp hU).2
  have hv := (Finset.mem_filter.mp hV).2
  subst j; subst k; subst l; subst m
  rfl

#print axioms integer_fourth_moment_by_dimension
#print axioms integer_four_dimension_correlation_above_cutoff
end GoldbachEvenClasses
