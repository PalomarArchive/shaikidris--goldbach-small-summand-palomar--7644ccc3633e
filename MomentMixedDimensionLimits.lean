module
public import MomentMixedBlockBounds
public import MomentSecondMomentLimits
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- One exact fixed-dimensional block of the normalized marked moment. -/
noncomputable def markedMomentDimensionBlock (M j k : ℕ) (w χ G : ℝ → ℝ)
    (J : Finset ℤ) (a : ℤ) (N : ℕ) (P : Finset ℕ) (Y L : ℝ) : ℝ :=
  ∑ S ∈ (J.erase a).powerset.filter (fun S => S.card = j),
    ∑ T ∈ (J.erase a).powerset.filter (fun T => T.card = k),
      markedAllPairCorrelation M N w χ G L Y P a (S,T)

/-- The evaluated diagonal coefficient summed over the actual subsets. -/
noncomputable def markedMomentDimensionMain (M j : ℕ) (w χ G : ℝ → ℝ)
    (J : Finset ℤ) (a : ℤ) (L : ℝ) : ℝ :=
  ∑ S ∈ (J.erase a).powersetCard j,
    ((markedScale L a (markedSubsetList j S) * markedSingular a (markedSubsetList j S)) *
      (markedSquareCoefficient M j w χ G : ℂ)).re

/-- For the paper's fixed cutoff M, finitely many diagonal and off-diagonal
block limits assemble to the actual marker-weighted mixed moment. -/
theorem normalized_marked_moment_of_dimension_limits
    (M : ℕ) (w χ G : ℝ → ℝ) (ρ : ℝ) (a : ℤ)
    (J : ℝ → Finset ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ) (Y : ℝ → ℝ)
    (target : ℝ → ℕ → ℕ)
    (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (hbase : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ n ∈ P L, (n:ℤ)+a = (target L n:ℤ)) ∧
      (∀ n ∈ P L, target L n ≠ 0) ∧
      (∀ d : ℕ, N L < d → G (Real.log d / L) = 0))
    (hdiag : ∀ j ≤ M, Tendsto (fun L : ℝ =>
      markedMomentDimensionBlock M j j w χ G (J L) a (N L) (P L) (Y L) L -
      markedMomentDimensionMain M j w χ G (J L) a L) atTop (𝓝 0))
    (hoff : ∀ j ≤ M, ∀ k ≤ M, j ≠ k → Tendsto (fun L : ℝ =>
      markedMomentDimensionBlock M j k w χ G (J L) a (N L) (P L) (Y L) L) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ =>
      (∑ n ∈ P L, Real.log n * ((fullPrimeMarker (target L n) L G)^2 *
        (simplexDeletedWeight (N L) n M w χ L (J L) a)^2)) / Y L -
      ∑ j ∈ Finset.range (M+1), markedMomentDimensionMain M j w χ G (J L) a L) atTop (𝓝 0) := by
  classical
  have hparts : ∀ j ∈ Finset.range (M+1), ∀ k ∈ Finset.range (M+1),
      Tendsto (fun L : ℝ => markedMomentDimensionBlock M j k w χ G (J L) a (N L) (P L) (Y L) L -
        if j = k then markedMomentDimensionMain M j w χ G (J L) a L else 0) atTop (𝓝 0) := by
    intro j hj k hk
    have hjM : j ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hkM : k ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    by_cases he : j = k
    · subst k
      simpa using hdiag j hjM
    · simpa [he] using hoff j hjM k hkM he
  have hsum : Tendsto (fun L : ℝ =>
      ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
        (markedMomentDimensionBlock M j k w χ G (J L) a (N L) (P L) (Y L) L -
          if j = k then markedMomentDimensionMain M j w χ G (J L) a L else 0)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (M+1)) (fun j hj =>
      tendsto_finsetSum (Finset.range (M+1)) (fun k hk => hparts j hj k hk))
  apply hsum.congr'
  filter_upwards [hbase] with L ⟨hL,hN,htarget,hp,hGs⟩
  have hmoment := marked_deleted_square_by_dimension (M := M) (P L) (J L) a (target L) w χ G L (Y L) ρ htarget hp hGs hL hN hχ
  change (∑ n ∈ P L, Real.log n * ((fullPrimeMarker (target L n) L G)^2 *
      (simplexDeletedWeight (N L) n M w χ L (J L) a)^2)) / Y L =
    ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
      markedMomentDimensionBlock M j k w χ G (J L) a (N L) (P L) (Y L) L at hmoment
  simp only [Finset.sum_sub_distrib]
  rw [hmoment]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp [hj]

#print axioms normalized_marked_moment_of_dimension_limits
end PrimeShifts
