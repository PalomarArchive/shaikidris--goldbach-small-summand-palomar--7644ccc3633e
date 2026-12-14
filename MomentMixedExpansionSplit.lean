module
public import MomentMixedOffDiagonal
public import MomentMixedCombinedCutoff
public import MomentConditionedDimensions
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped SchwartzMap ContDiff Topology

/-- The normalized four-block correlation associated with an arbitrary
ordered pair of deleted-list subsets. -/
noncomputable def markedAllPairCorrelation (M N : ℕ) (w χ G : ℝ → ℝ)
    (L Y : ℝ) (P : Finset ℕ) (a : ℤ) (p : Finset ℤ × Finset ℤ) : ℝ :=
  divisorCorrelation P (boundedCorrelationTuples ((1+1)+(p.1.card+p.2.card)) (N^4))
    (markedPairShift p.1.card p.2.card a p) (markedPairTest M p.1.card p.2.card w χ G L) / Y

/-- The actual normalized marker-weighted deleted square splits exactly into
its diagonal and unequal-subset four-block correlations. -/
theorem marked_deleted_square_split {N M : ℕ} (P : Finset ℕ)
    (J : Finset ℤ) (a : ℤ) (target : ℕ → ℕ) (w χ G : ℝ → ℝ) (L Y ρ : ℝ)
    (htarget : ∀ n ∈ P, (n:ℤ)+a = (target n:ℤ))
    (hp : ∀ n ∈ P, target n ≠ 0)
    (hGsupport : ∀ d : ℕ, N < d → G (Real.log d / L) = 0)
    (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N) (hχ : ∀ x, ρ ≤ |x| → χ x = 0) :
    (∑ n ∈ P, Real.log n * ((fullPrimeMarker (target n) L G)^2 *
      (simplexDeletedWeight N n M w χ L J a)^2)) / Y =
    (∑ p ∈ (((J.erase a).powerset).product ((J.erase a).powerset)).filter (fun p => p.1 ≠ p.2),
      markedAllPairCorrelation M N w χ G L Y P a p) +
    ∑ S ∈ (J.erase a).powerset, markedAllPairCorrelation M N w χ G L Y P a (S,S) := by
  classical
  rw [marker_deleted_square_combined_cutoff P J a target w χ L G htarget hp hGsupport ρ hL hN hχ]
  simp only [Finset.sum_div]
  rw [subset_square_sum_split]
  have hmark : Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => a) = (fun _ : Fin (1+1) => a) := by
    funext i
    fin_cases i <;> rfl
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    simp only [markedAllPairCorrelation, markedPairShift, markedPairTest, dite_true, hmark]
  · apply Finset.sum_congr rfl
    intro S hS
    simp only [markedAllPairCorrelation, markedPairShift, markedPairTest, dite_true, hmark]

#print axioms marked_deleted_square_split
end PrimeShifts
