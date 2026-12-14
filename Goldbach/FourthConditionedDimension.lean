module
public import Goldbach.IntegerFourthDimension
public import Goldbach.IntegerConditionedRestriction
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- The four-block correlation on one residue class, with each divisor
coordinate restricted to be coprime to the conditioning modulus. -/
noncomputable def integerConditionedFourDimensionCorrelation (M j k l m : ℕ) (w χ : ℝ → ℝ)
    (L : ℝ) (N : ℕ) (P : Finset ℕ) (Y : ℝ) (W b : ℕ)
    (p : (Finset ℤ × Finset ℤ) × (Finset ℤ × Finset ℤ)) : ℝ :=
  integerDivisorCorrelation (P.filter (fun n => n % W = b))
    ((boundedCorrelationTuples ((j+k)+(l+m)) N).filter (fun d => ∀ i, (d i).Coprime W))
    (fourDimensionShift j k l m p)
    (correlationPairTest
      (correlationPairTest (truncatedCumulativeSimplexTest M w χ L j) (truncatedCumulativeSimplexTest M w χ L k))
      (correlationPairTest (truncatedCumulativeSimplexTest M w χ L l) (truncatedCumulativeSimplexTest M w χ L m))) / Y

/-- The actual conditioned fourth moment is exactly the sum of its fixed
four-block correlations with primorial-coprime divisor coordinates. -/
theorem integer_conditioned_fourth_moment_by_dimension {N M K : ℕ}
    (P : Finset ℕ) (J : Finset ℤ) (w χ : ℝ → ℝ) (L ρ Y : ℝ) (W b : ℕ)
    (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N) (hNK : N^4 ≤ K)
    (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (hgood : ∀ a ∈ J, shiftGoodInClass W b a)
    (hnz : ∀ n ∈ P.filter (fun n => n % W = b), ∀ a ∈ J, (n:ℤ)+a ≠ 0) :
    (∑ n ∈ P.filter (fun n => n % W = b),
      (fullSimplexDivisorWeight n M w χ L J)^4) / Y =
      ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
      ∑ l ∈ Finset.range (M+1), ∑ m ∈ Finset.range (M+1),
      ∑ p ∈ fourDimensionFamily J j k l m,
        integerConditionedFourDimensionCorrelation M j k l m w χ L K P Y W b p := by
  classical
  rw [integer_fourth_moment_by_dimension (P.filter (fun n => n % W = b)) J w χ L ρ Y hL hN hNK hχ hnz]
  apply Finset.sum_congr rfl; intro j hj
  apply Finset.sum_congr rfl; intro k hk
  apply Finset.sum_congr rfl; intro l hl
  apply Finset.sum_congr rfl; intro m hm
  apply Finset.sum_congr rfl; intro p hp
  have ⟨hpJ,_,_,_,_⟩ := four_dimension_family_facts J j k l m p hp
  have ⟨hv,_⟩ := four_dimension_family_shift_union J j k l m p hp
  have ⟨hl,hr⟩ := Finset.mem_product.mp hpJ
  have ⟨ha,hb⟩ := Finset.mem_product.mp hl
  have ⟨hc,hd⟩ := Finset.mem_product.mp hr
  have hu : fourSubsetUnion p ⊆ J :=
    Finset.union_subset (Finset.union_subset (Finset.mem_powerset.mp ha) (Finset.mem_powerset.mp hb))
      (Finset.union_subset (Finset.mem_powerset.mp hc) (Finset.mem_powerset.mp hd))
  have hshift : ∀ i, shiftGoodInClass W b (fourDimensionShift j k l m p i) := by
    intro i
    apply hgood
    apply hu
    rw [← hv]
    simp only [shiftValues, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨i,rfl⟩
  unfold integerFourDimensionCorrelation integerConditionedFourDimensionCorrelation
  rw [integer_conditioned_correlation_restrict_coprime _ _ _ _ W b hshift]

#print axioms integer_conditioned_fourth_moment_by_dimension
end GoldbachEvenClasses
