module
public import Goldbach.MarkedExpansionBridge
public import MomentDimensionPartition
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- A marked correlation vanishes if either deleted-test dimension exceeds
the fixed truncation. -/
theorem integer_marked_correlation_above_cutoff (M : ℕ) (w χ G : ℝ → ℝ)
    (σ θ L : ℝ) (b : ℕ) (a : ℤ) (S T : Finset ℤ)
    (h : M < S.card ∨ M < T.card) :
    integerFixedMarkedCorrelation M S.card T.card w χ G σ θ L b a S T = 0 := by
  classical
  rcases h with hS | hT
  · have hS' : ¬ S.card + 1 ≤ M := by omega
    simp [integerFixedMarkedCorrelation, markedPairTest, divisorCoefficient,
      correlationPairTest, truncatedCumulativeSimplexTest, Nat.not_le_of_gt hS, hS']
  · have hT' : ¬ T.card + 1 ≤ M := by omega
    simp [integerFixedMarkedCorrelation, markedPairTest, divisorCoefficient,
      correlationPairTest, truncatedCumulativeSimplexTest, Nat.not_le_of_gt hT, hT']

/-- Marked integer correlations partition exactly into fixed-dimension blocks. -/
theorem integer_marked_correlations_by_dimension (M : ℕ) (w χ G : ℝ → ℝ)
    (σ θ L : ℝ) (b : ℕ) (a : ℤ) (J : Finset ℤ) :
    (∑ S ∈ J.powerset, ∑ T ∈ J.powerset,
      integerFixedMarkedCorrelation M S.card T.card w χ G σ θ L b a S T) =
    ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
      ∑ S ∈ J.powerset.filter (fun S => S.card = j),
      ∑ T ∈ J.powerset.filter (fun T => T.card = k),
        integerFixedMarkedCorrelation M S.card T.card w χ G σ θ L b a S T := by
  classical
  let B := J.powerset
  let A := B.filter (fun S => S.card ≤ M)
  let f : Finset ℤ → Finset ℤ → ℝ := fun S T =>
    integerFixedMarkedCorrelation M S.card T.card w χ G σ θ L b a S T
  have hA : A ⊆ B := Finset.filter_subset _ _
  have hcard : ∀ S ∈ A, S.card ≤ M := fun S hS => (Finset.mem_filter.mp hS).2
  have hrestrict : (∑ S ∈ A, ∑ T ∈ A, f S T) = ∑ S ∈ B, ∑ T ∈ B, f S T := by
    calc
      _ = ∑ S ∈ A, ∑ T ∈ B, f S T := by
        apply Finset.sum_congr rfl
        intro S hS
        apply Finset.sum_subset hA
        intro T hT hnot
        have ht : M < T.card := by
          have : ¬ T.card ≤ M := by intro hh; exact hnot (Finset.mem_filter.mpr ⟨hT,hh⟩)
          omega
        exact integer_marked_correlation_above_cutoff M w χ G σ θ L b a S T (Or.inr ht)
      _ = _ := by
        apply Finset.sum_subset hA
        intro S hS hnot
        have hs : M < S.card := by
          have : ¬ S.card ≤ M := by intro hh; exact hnot (Finset.mem_filter.mpr ⟨hS,hh⟩)
          omega
        apply Finset.sum_eq_zero
        intro T hT
        exact integer_marked_correlation_above_cutoff M w χ G σ θ L b a S T (Or.inl hs)
  change (∑ S ∈ B, ∑ T ∈ B, f S T) = _
  rw [← hrestrict, subset_pair_sum_by_dimension A M hcard f]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  have hjM : j ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hkM : k ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hjfilter : A.filter (fun S => S.card = j) = B.filter (fun S => S.card = j) := by
    ext S
    simp only [A, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hS,_⟩,heq⟩; exact ⟨hS,heq⟩
    · rintro ⟨hS,heq⟩; exact ⟨⟨hS,by omega⟩,heq⟩
  have hkfilter : A.filter (fun S => S.card = k) = B.filter (fun S => S.card = k) := by
    ext S
    simp only [A, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hS,_⟩,heq⟩; exact ⟨hS,heq⟩
    · rintro ⟨hS,heq⟩; exact ⟨⟨hS,by omega⟩,heq⟩
  rw [hjfilter,hkfilter]

#print axioms integer_marked_correlation_above_cutoff
#print axioms integer_marked_correlations_by_dimension
end GoldbachEvenClasses
