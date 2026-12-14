module
public import MomentDimensionPartition
public import MomentPrimeSourceSaving
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

noncomputable def momentDimensionBlock (M j k : ℕ) (w χ : ℝ → ℝ)
    (J : Finset ℤ) (N : ℕ) (P : Finset ℕ) (Y L : ℝ) : ℝ :=
  ∑ S ∈ J.powerset.filter (fun S => S.card = j),
    ∑ T ∈ J.powerset.filter (fun T => T.card = k),
      fixedDimensionCorrelation M j k w χ L (N*N) P Y (S,T)

noncomputable def momentDimensionMain (M j : ℕ) (w χ : ℝ → ℝ)
    (J : Finset ℤ) (L : ℝ) : ℝ :=
  (∑ S ∈ J.powerset.filter (fun S => S.card = j),
    (fixedDimensionWeight j L S S).re) *
    (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
      (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ)

/-- Finite-dimensional diagonal and off-diagonal limits assemble into the
concrete normalized second moment. The individual limits remain explicit. -/
theorem normalized_second_moment_of_dimension_limits
    (M : ℕ) (w χ : ℝ → ℝ) (ρ : ℝ)
    (J : ℝ → Finset ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ) (Y : ℝ → ℝ)
    (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (hbase : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ n ∈ P L, ∀ a ∈ J L, (n:ℤ)+a ≠ 0))
    (hdiag : ∀ j ≤ M, Tendsto (fun L : ℝ =>
      momentDimensionBlock M j j w χ (J L) (N L) (P L) (Y L) L -
      momentDimensionMain M j w χ (J L) L) atTop (𝓝 0))
    (hoff : ∀ j ≤ M, ∀ k ≤ M, j ≠ k → Tendsto (fun L : ℝ =>
      momentDimensionBlock M j k w χ (J L) (N L) (P L) (Y L) L) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ =>
      (∑ n ∈ P L, Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) / Y L -
      ∑ j ∈ Finset.range (M+1), momentDimensionMain M j w χ (J L) L) atTop (𝓝 0) := by
  classical
  have hparts : ∀ j ∈ Finset.range (M+1), ∀ k ∈ Finset.range (M+1),
      Tendsto (fun L : ℝ => momentDimensionBlock M j k w χ (J L) (N L) (P L) (Y L) L -
        if j = k then momentDimensionMain M j w χ (J L) L else 0) atTop (𝓝 0) := by
    intro j hj k hk
    have hjM : j ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hkM : k ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    by_cases he : j = k
    · subst k
      simpa using hdiag j hjM
    · simpa [he] using hoff j hjM k hkM he
  have hsum : Tendsto (fun L : ℝ =>
      ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
        (momentDimensionBlock M j k w χ (J L) (N L) (P L) (Y L) L -
          if j = k then momentDimensionMain M j w χ (J L) L else 0)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (M+1)) (fun j hj =>
      tendsto_finsetSum (Finset.range (M+1)) (fun k hk => hparts j hj k hk))
  apply hsum.congr'
  filter_upwards [hbase] with L ⟨hL,hN,hnz⟩
  have hmoment := normalized_second_moment_by_dimension (M := M) (P L) (J L) w χ L ρ (Y L) hL hN hχ hnz
  change (∑ n ∈ P L, Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) / Y L =
    ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
      momentDimensionBlock M j k w χ (J L) (N L) (P L) (Y L) L at hmoment
  simp only [Finset.sum_sub_distrib]
  rw [hmoment]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp [hj]

#print axioms normalized_second_moment_of_dimension_limits
end PrimeShifts
