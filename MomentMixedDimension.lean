module
public import MomentMixedExpansionSplit
public import MomentMixedDiagonalAggregate
public import MomentDimensionPartition
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped SchwartzMap ContDiff Topology

/-- The deleted-list four-block correlation vanishes if either subset
exceeds the truncation cutoff. -/
theorem marked_pair_correlation_above_cutoff (M N : ℕ) (w χ G : ℝ → ℝ)
    (L Y : ℝ) (P : Finset ℕ) (a : ℤ) (S T : Finset ℤ)
    (h : M < S.card ∨ M < T.card) :
    markedAllPairCorrelation M N w χ G L Y P a (S,T) = 0 := by
  classical
  rcases h with hS | hT
  · have hS' : ¬ S.card + 1 ≤ M := by omega
    simp [markedAllPairCorrelation,markedPairTest,markedPairShift,divisorCorrelation,
      divisorCoefficient,correlationPairTest,truncatedCumulativeSimplexTest,Nat.not_le_of_gt hS,hS']
  · have hT' : ¬ T.card + 1 ≤ M := by omega
    simp [markedAllPairCorrelation,markedPairTest,markedPairShift,divisorCorrelation,
      divisorCoefficient,correlationPairTest,truncatedCumulativeSimplexTest,Nat.not_le_of_gt hT,hT']

/-- The normalized marked deleted-square moment is exactly a finite sum of
fixed-dimensional four-block correlations up to the cutoff. -/
theorem marked_deleted_square_by_dimension {N M : ℕ} (P : Finset ℕ)
    (J : Finset ℤ) (a : ℤ) (target : ℕ → ℕ) (w χ G : ℝ → ℝ) (L Y ρ : ℝ)
    (htarget : ∀ n ∈ P, (n:ℤ)+a = (target n:ℤ))
    (hp : ∀ n ∈ P, target n ≠ 0)
    (hGsupport : ∀ d : ℕ, N < d → G (Real.log d / L) = 0)
    (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N) (hχ : ∀ x, ρ ≤ |x| → χ x = 0) :
    (∑ n ∈ P, Real.log n * ((fullPrimeMarker (target n) L G)^2 *
      (simplexDeletedWeight N n M w χ L J a)^2)) / Y =
      ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
        ∑ S ∈ (J.erase a).powerset.filter (fun S => S.card = j),
          ∑ T ∈ (J.erase a).powerset.filter (fun T => T.card = k),
            markedAllPairCorrelation M N w χ G L Y P a (S,T) := by
  classical
  let B := (J.erase a).powerset
  let A := B.filter (fun S => S.card ≤ M)
  let f : Finset ℤ → Finset ℤ → ℝ := fun S T => markedAllPairCorrelation M N w χ G L Y P a (S,T)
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
        exact marked_pair_correlation_above_cutoff M N w χ G L Y P a S T (Or.inr ht)
      _ = _ := by
        apply Finset.sum_subset hA
        intro S hS hnot
        have hs : M < S.card := by
          have : ¬ S.card ≤ M := by intro hh; exact hnot (Finset.mem_filter.mpr ⟨hS,hh⟩)
          omega
        apply Finset.sum_eq_zero
        intro T hT
        exact marked_pair_correlation_above_cutoff M N w χ G L Y P a S T (Or.inl hs)
  have hfull : (∑ n ∈ P, Real.log n * ((fullPrimeMarker (target n) L G)^2 *
      (simplexDeletedWeight N n M w χ L J a)^2)) / Y = ∑ S ∈ B, ∑ T ∈ B, f S T := by
    rw [marker_deleted_square_combined_cutoff P J a target w χ L G htarget hp hGsupport ρ hL hN hχ]
    simp only [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro S hS
    apply Finset.sum_congr rfl
    intro T hT
    have hmark : Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => a) = (fun _ : Fin (1+1) => a) := by
      funext i
      fin_cases i <;> rfl
    simp only [f,markedAllPairCorrelation,markedPairShift,markedPairTest,dite_true,hmark]
  rw [hfull, ← hrestrict, subset_pair_sum_by_dimension A M hcard f]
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

/-- Within a fixed dimension block the actual correlation has the same
shape used in the off-diagonal bound. -/
theorem marked_correlation_fixed_dimension (M N j k : ℕ) (w χ G : ℝ → ℝ)
    (L Y : ℝ) (P : Finset ℕ) (a : ℤ) (S T : Finset ℤ)
    (hs : S.card = j) (ht : T.card = k) :
    markedAllPairCorrelation M N w χ G L Y P a (S,T) =
      divisorCorrelation P (boundedCorrelationTuples ((1+1)+(j+k)) (N^4))
        (markedPairShift j k a (S,T)) (markedPairTest M j k w χ G L) / Y := by
  subst j
  subst k
  rfl

/-- The diagonal fixed-dimension representation is the same one used by the
verified diagonal subset sum. -/
theorem marked_correlation_diagonal_fixed (M N j : ℕ) (w χ G : ℝ → ℝ)
    (L Y : ℝ) (P : Finset ℕ) (a : ℤ) (S : Finset ℤ) (hs : S.card = j) :
    markedAllPairCorrelation M N w χ G L Y P a (S,S) =
      divisorCorrelation P (boundedCorrelationTuples ((1+1)+(j+j)) (N^4))
        (markedShift a (markedSubsetList j S)) (markedCorrelationTest M j w χ G L) / Y := by
  classical
  subst j
  simp [markedAllPairCorrelation,markedPairShift,markedPairTest,markedShift,markedSubsetList,markedCorrelationTest]

#print axioms marked_correlation_diagonal_fixed
#print axioms marked_correlation_fixed_dimension
#print axioms marked_deleted_square_by_dimension
#print axioms marked_pair_correlation_above_cutoff
end PrimeShifts
