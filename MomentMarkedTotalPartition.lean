module
public import MomentMarkedOffTotal
public import MomentMarkedCoefficient
public import MomentMarkedBlockSplit
public import MomentMarkedOffBlockLimit
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped Topology SchwartzMap ContDiff

/-- Unequal subset pairs in a fixed pair of dimension blocks. -/
noncomputable def markedDimensionOffPairs (J : Finset ℤ) (j k : ℕ) :
    Finset (Finset ℤ × Finset ℤ) := by
  classical
  exact (dimensionPairFamily J j k).filter (fun p => p.1 ≠ p.2)

/-- A mixed-moment block consists of the unequal pairs plus the diagonal
when the two subset dimensions coincide. -/
theorem marked_dimension_block_split
    (M j k : ℕ) (w χ G : ℝ → ℝ) (J : Finset ℤ) (a : ℤ)
    (N : ℕ) (P : Finset ℕ) (Y L : ℝ) :
    markedMomentDimensionBlock M j k w χ G J a N P Y L =
      (∑ p ∈ markedDimensionOffPairs (J.erase a) j k, markedAllPairCorrelation M N w χ G L Y P a p) +
      if j = k then ∑ S ∈ (J.erase a).powersetCard j,
        markedAllPairCorrelation M N w χ G L Y P a (S,S) else 0 := by
  classical
  by_cases hjk : j = k
  · subst k
    have he : markedMomentDimensionBlock M j j w χ G J a N P Y L =
        markedMomentDimensionBlock M j j w χ G (J.erase a) a N P Y L := by
      simp [markedMomentDimensionBlock]
    rw [he, marked_equal_dimension_block_split M j w χ G (J.erase a) a N P Y L (Finset.notMem_erase a J)]
    have hQ : markedDimensionOffPairs (J.erase a) j j = markedEqualDimensionOffPairs (J.erase a) j := by
      have hf : (J.erase a).powerset.filter (fun S => S.card = j) = (J.erase a).powersetCard j := by
        ext S
        simp only [Finset.mem_filter,Finset.mem_powerset,Finset.mem_powersetCard]
      simp [markedDimensionOffPairs,dimensionPairFamily,markedEqualDimensionOffPairs,hf]
    simp [hQ]
  · have hJ : a ∉ J.erase a := Finset.notMem_erase a J
    have he : markedMomentDimensionBlock M j k w χ G J a N P Y L =
        markedMomentDimensionBlock M j k w χ G (J.erase a) a N P Y L := by
      simp [markedMomentDimensionBlock]
    rw [he, marked_dimension_block_eq_pair_sum M j k w χ G (J.erase a) a N P Y L hJ]
    have hQ : markedDimensionOffPairs (J.erase a) j k = dimensionPairFamily (J.erase a) j k := by
      apply Finset.filter_eq_self.mpr
      intro p hp
      exact (dimension_pair_family_offdiagonal (J.erase a) j k hjk p hp).2.2
    simp [hjk,hQ]

/-- For one marked shift the exact mixed-moment error splits into all
unequal-pair blocks and the diagonal-minus-main errors. -/
theorem marked_moment_pointwise_error_split {N M : ℕ} (P : Finset ℕ)
    (J : Finset ℤ) (a : ℤ) (target : ℕ → ℕ) (w χ G : ℝ → ℝ) (L Y ρ : ℝ)
    (htarget : ∀ n ∈ P, (n:ℤ)+a = (target n:ℤ))
    (hp : ∀ n ∈ P, target n ≠ 0)
    (hGsupport : ∀ d : ℕ, N < d → G (Real.log d / L) = 0)
    (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N) (hχ : ∀ x, ρ ≤ |x| → χ x = 0) :
    (∑ n ∈ P, Real.log n * ((fullPrimeMarker (target n) L G)^2 *
      (simplexDeletedWeight N n M w χ L J a)^2)) / Y -
      ∑ j ∈ Finset.range (M+1), markedMomentDimensionMain M j w χ G J a L =
      (∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
        ∑ p ∈ markedDimensionOffPairs (J.erase a) j k,
          markedAllPairCorrelation M N w χ G L Y P a p) +
      ∑ j ∈ Finset.range (M+1),
        ((∑ S ∈ (J.erase a).powersetCard j, markedAllPairCorrelation M N w χ G L Y P a (S,S)) -
          markedMomentDimensionMain M j w χ G J a L) := by
  classical
  have hmoment := marked_deleted_square_by_dimension (M := M) P J a target w χ G L Y ρ htarget hp hGsupport hL hN hχ
  change (∑ n ∈ P, Real.log n * ((fullPrimeMarker (target n) L G)^2 *
      (simplexDeletedWeight N n M w χ L J a)^2)) / Y =
    ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
      markedMomentDimensionBlock M j k w χ G J a N P Y L at hmoment
  rw [hmoment]
  simp_rw [marked_dimension_block_split]
  simp only [Finset.sum_add_distrib]
  have hdiag : (∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
      if j = k then ∑ S ∈ (J.erase a).powersetCard j, markedAllPairCorrelation M N w χ G L Y P a (S,S) else 0) =
      ∑ j ∈ Finset.range (M+1), ∑ S ∈ (J.erase a).powersetCard j, markedAllPairCorrelation M N w χ G L Y P a (S,S) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [hj]
  rw [hdiag, Finset.sum_sub_distrib]
  ring

/-- Finite-cutoff marked moments assemble from their summed off-diagonal
and diagonal error limits, with the exact (j+1) coefficient. -/
theorem marked_total_moment_of_summed_errors
    (M : ℕ) (w χ G : ℝ → ℝ) (ρ : ℝ)
    (J : ℝ → Finset ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ) (Y : ℝ → ℝ)
    (target : ℝ → ℤ → ℕ → ℕ)
    (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (hbase : ∀ᶠ L : ℝ in atTop, 0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ d : ℕ, N L < d → G (Real.log d / L) = 0) ∧
      (∀ a ∈ J L, (∀ n ∈ P L, (n:ℤ)+a = (target L a n:ℤ)) ∧
        (∀ n ∈ P L, target L a n ≠ 0)))
    (hoff : ∀ j ≤ M, ∀ k ≤ M, Tendsto (fun L : ℝ =>
      ∑ a ∈ J L, ∑ p ∈ markedDimensionOffPairs ((J L).erase a) j k,
        markedAllPairCorrelation M (N L) w χ G L (Y L) (P L) a p) atTop (𝓝 0))
    (hdiag : ∀ j ≤ M, Tendsto (fun L : ℝ =>
      ∑ a ∈ J L, ((∑ S ∈ ((J L).erase a).powersetCard j,
          markedAllPairCorrelation M (N L) w χ G L (Y L) (P L) a (S,S)) -
        markedMomentDimensionMain M j w χ G (J L) a L)) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ =>
      (∑ a ∈ J L, (∑ n ∈ P L, Real.log n * ((fullPrimeMarker (target L a n) L G)^2 *
        (simplexDeletedWeight (N L) n M w χ L (J L) a)^2)) / Y L) -
      ∑ j ∈ Finset.range (M+1), (j+1 : ℝ) * ∑ T ∈ (J L).powersetCard (j+1),
        (markedSetWeight L T * (markedSquareCoefficient M j w χ G : ℂ)).re) atTop (𝓝 0) := by
  classical
  have ho : Tendsto (fun L : ℝ => ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
      ∑ a ∈ J L, ∑ p ∈ markedDimensionOffPairs ((J L).erase a) j k,
        markedAllPairCorrelation M (N L) w χ G L (Y L) (P L) a p) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (M+1)) (fun j hj =>
      tendsto_finsetSum (Finset.range (M+1)) (fun k hk =>
        hoff j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))))
  have hd : Tendsto (fun L : ℝ => ∑ j ∈ Finset.range (M+1), ∑ a ∈ J L,
      ((∑ S ∈ ((J L).erase a).powersetCard j, markedAllPairCorrelation M (N L) w χ G L (Y L) (P L) a (S,S)) -
        markedMomentDimensionMain M j w χ G (J L) a L)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (M+1)) (fun j hj =>
      hdiag j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have hsum : Tendsto (fun L : ℝ =>
      (∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
        ∑ a ∈ J L, ∑ p ∈ markedDimensionOffPairs ((J L).erase a) j k,
          markedAllPairCorrelation M (N L) w χ G L (Y L) (P L) a p) +
      ∑ j ∈ Finset.range (M+1), ∑ a ∈ J L,
        ((∑ S ∈ ((J L).erase a).powersetCard j, markedAllPairCorrelation M (N L) w χ G L (Y L) (P L) a (S,S)) -
          markedMomentDimensionMain M j w χ G (J L) a L)) atTop (𝓝 0) := by simpa using ho.add hd
  apply hsum.congr'
  filter_upwards [hbase] with L ⟨hL,hN,hGsupport,htarget⟩
  have hmain : (∑ a ∈ J L, ∑ j ∈ Finset.range (M+1), markedMomentDimensionMain M j w χ G (J L) a L) =
      ∑ j ∈ Finset.range (M+1), (j+1 : ℝ) * ∑ T ∈ (J L).powersetCard (j+1),
        (markedSetWeight L T * (markedSquareCoefficient M j w χ G : ℂ)).re := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    exact marked_diagonal_main_sum_reindex M j w χ G (J L) L
  have hoffcomm : (∑ a ∈ J L, ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
      ∑ p ∈ markedDimensionOffPairs ((J L).erase a) j k,
        markedAllPairCorrelation M (N L) w χ G L (Y L) (P L) a p) =
      ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1), ∑ a ∈ J L,
        ∑ p ∈ markedDimensionOffPairs ((J L).erase a) j k,
          markedAllPairCorrelation M (N L) w χ G L (Y L) (P L) a p := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_comm]
  have hdiagcomm : (∑ a ∈ J L, ∑ j ∈ Finset.range (M+1),
      ((∑ S ∈ ((J L).erase a).powersetCard j, markedAllPairCorrelation M (N L) w χ G L (Y L) (P L) a (S,S)) -
        markedMomentDimensionMain M j w χ G (J L) a L)) =
      ∑ j ∈ Finset.range (M+1), ∑ a ∈ J L,
        ((∑ S ∈ ((J L).erase a).powersetCard j, markedAllPairCorrelation M (N L) w χ G L (Y L) (P L) a (S,S)) -
          markedMomentDimensionMain M j w χ G (J L) a L) := Finset.sum_comm
  have hpoint : ∀ a ∈ J L,
      (∑ n ∈ P L, Real.log n * ((fullPrimeMarker (target L a n) L G)^2 *
        (simplexDeletedWeight (N L) n M w χ L (J L) a)^2)) / Y L -
      ∑ j ∈ Finset.range (M+1), markedMomentDimensionMain M j w χ G (J L) a L =
      (∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
        ∑ p ∈ markedDimensionOffPairs ((J L).erase a) j k,
          markedAllPairCorrelation M (N L) w χ G L (Y L) (P L) a p) +
      ∑ j ∈ Finset.range (M+1),
        ((∑ S ∈ ((J L).erase a).powersetCard j, markedAllPairCorrelation M (N L) w χ G L (Y L) (P L) a (S,S)) -
          markedMomentDimensionMain M j w χ G (J L) a L) := by
    intro a ha
    have ⟨ht,hp⟩ := htarget a ha
    exact marked_moment_pointwise_error_split (P L) (J L) a (target L a) w χ G L (Y L) ρ ht hp hGsupport hL hN hχ
  have he : (∑ a ∈ J L,
      ((∑ n ∈ P L, Real.log n * ((fullPrimeMarker (target L a n) L G)^2 *
        (simplexDeletedWeight (N L) n M w χ L (J L) a)^2)) / Y L -
      ∑ j ∈ Finset.range (M+1), markedMomentDimensionMain M j w χ G (J L) a L)) =
      ∑ a ∈ J L, ((∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
        ∑ p ∈ markedDimensionOffPairs ((J L).erase a) j k, markedAllPairCorrelation M (N L) w χ G L (Y L) (P L) a p) +
      ∑ j ∈ Finset.range (M+1), ((∑ S ∈ ((J L).erase a).powersetCard j,
        markedAllPairCorrelation M (N L) w χ G L (Y L) (P L) a (S,S)) -
        markedMomentDimensionMain M j w χ G (J L) a L)) := Finset.sum_congr rfl hpoint
  simp only [Finset.sum_add_distrib] at he
  rw [hoffcomm,hdiagcomm] at he
  simp only [Finset.sum_sub_distrib] at he
  rw [hmain] at he
  simpa only [Finset.sum_sub_distrib] using he.symm

#print axioms marked_total_moment_of_summed_errors
#print axioms marked_moment_pointwise_error_split
#print axioms marked_dimension_block_split
end PrimeShifts
