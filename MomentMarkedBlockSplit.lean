module
public import MomentMarkedDiagonalSaving
public import MomentMixedDimensionLimits
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped Topology SchwartzMap ContDiff

/-- Equal-size pairs with distinct subsets form the off-diagonal part of an
actual marked dimension block. -/
noncomputable def markedEqualDimensionOffPairs (J : Finset ℤ) (j : ℕ) :
    Finset (Finset ℤ × Finset ℤ) := by
  classical
  exact ((J.powersetCard j).product (J.powersetCard j)).filter (fun p => p.1 ≠ p.2)

theorem marked_equal_off_pairs_subset (J : Finset ℤ) (j : ℕ) :
    markedEqualDimensionOffPairs J j ⊆ J.powerset.product J.powerset := by
  classical
  intro p hp
  have ⟨hpair,_⟩ := Finset.mem_filter.mp hp
  have ⟨hS,hT⟩ := Finset.mem_product.mp hpair
  exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hS).1,
    Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hT).1⟩

theorem marked_equal_off_pairs_dims (J : Finset ℤ) (a : ℤ) (j : ℕ) (ha : a ∉ J) :
    ∀ p ∈ markedEqualDimensionOffPairs J j,
      p.1.card = j ∧ p.2.card = j ∧ a ∉ p.1 ∧ a ∉ p.2 ∧ p.1 ≠ p.2 := by
  classical
  intro p hp
  have ⟨hpair,hne⟩ := Finset.mem_filter.mp hp
  have ⟨hS,hT⟩ := Finset.mem_product.mp hpair
  have ⟨hSJ,hs⟩ := Finset.mem_powersetCard.mp hS
  have ⟨hTJ,ht⟩ := Finset.mem_powersetCard.mp hT
  exact ⟨hs,ht,fun h => ha (hSJ h),fun h => ha (hTJ h),hne⟩

/-- The equal-dimension marked block is exactly its unequal-pair sum plus
its diagonal sum. -/
theorem marked_equal_dimension_block_split
    (M j : ℕ) (w χ G : ℝ → ℝ) (J : Finset ℤ) (a : ℤ)
    (N : ℕ) (P : Finset ℕ) (Y L : ℝ) (ha : a ∉ J) :
    markedMomentDimensionBlock M j j w χ G J a N P Y L =
      (∑ p ∈ markedEqualDimensionOffPairs J j, markedAllPairCorrelation M N w χ G L Y P a p) +
      ∑ S ∈ J.powersetCard j, markedAllPairCorrelation M N w χ G L Y P a (S,S) := by
  classical
  have hfilter : J.powerset.filter (fun S => S.card = j) = J.powersetCard j := by
    ext S
    simp only [Finset.mem_filter,Finset.mem_powerset,Finset.mem_powersetCard]
  simp only [markedMomentDimensionBlock,Finset.erase_eq_of_notMem ha,hfilter]
  exact subset_square_sum_split (J.powersetCard j)
    (fun S T => markedAllPairCorrelation M N w χ G L Y P a (S,T))

/-- Error bounds on the two pieces combine without altering the main term. -/
theorem marked_equal_dimension_block_error
    (M j : ℕ) (w χ G : ℝ → ℝ) (J : Finset ℤ) (a : ℤ)
    (N : ℕ) (P : Finset ℕ) (Y L U V : ℝ) (ha : a ∉ J)
    (hoff : |∑ p ∈ markedEqualDimensionOffPairs J j,
      markedAllPairCorrelation M N w χ G L Y P a p| ≤ U)
    (hdiag : |(∑ S ∈ J.powersetCard j, markedAllPairCorrelation M N w χ G L Y P a (S,S)) -
      markedMomentDimensionMain M j w χ G J a L| ≤ V) :
    |markedMomentDimensionBlock M j j w χ G J a N P Y L -
      markedMomentDimensionMain M j w χ G J a L| ≤ U+V := by
  rw [marked_equal_dimension_block_split M j w χ G J a N P Y L ha]
  calc
    _ = |(∑ p ∈ markedEqualDimensionOffPairs J j, markedAllPairCorrelation M N w χ G L Y P a p) +
        ((∑ S ∈ J.powersetCard j, markedAllPairCorrelation M N w χ G L Y P a (S,S)) -
          markedMomentDimensionMain M j w χ G J a L)| := by congr 1; ring
    _ ≤ |∑ p ∈ markedEqualDimensionOffPairs J j, markedAllPairCorrelation M N w χ G L Y P a p| +
        |(∑ S ∈ J.powersetCard j, markedAllPairCorrelation M N w χ G L Y P a (S,S)) -
          markedMomentDimensionMain M j w χ G J a L| := abs_add_le _ _
    _ ≤ U+V := add_le_add hoff hdiag

/-- Under the two explicit progression savings, the equal-dimension actual
mixed-moment block has a uniform vanishing error envelope. -/
theorem marked_equal_dimension_vanishing_envelope
    (M j : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ Co Bo Cdo Cd Bd Cdd : ℝ, ∃ bo bd : ℕ,
      0 ≤ Co ∧ 0 ≤ Bo ∧ 0 ≤ Cdo ∧ 0 ≤ Cd ∧ 0 ≤ Bd ∧ 0 ≤ Cdd ∧
      ∀ᶠ L : ℝ in atTop, ∀ (J : Finset ℤ) (a : ℤ) (D : ℤ) (N : ℕ)
      (P : Finset ℕ) (Y A z : ℝ) (E : ℕ → ℝ) (R : ℕ),
      a ∉ J → (J.card : ℝ) ≤ C₀*L → L ≤ z → 1 ≤ D → (D : ℝ) ≤ Real.exp L →
      (∀ S ∈ J.powersetCard j, (∀ t, markedShift a (markedSubsetList j S) t ≠ 0) ∧
        (∀ t, |markedShift a (markedSubsetList j S) t| ≤ D)) →
      (∀ p ∈ markedEqualDimensionOffPairs J j,
        (∀ t, markedPairShift j j a p t ≠ 0) ∧ (∀ t, |markedPairShift j j a p t| ≤ D)) →
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ ((N^4 : ℕ) : ℝ) →
      2 ≤ N^4 → 1 ≤ Real.log ((N^4 : ℕ) : ℝ) → 0 < Y → 1 ≤ z → Real.log ((N^4 : ℕ) : ℝ) ≤ z →
      0 ≤ A → A ≤ Y*z^R → (∀ q, 0 ≤ E q) →
      (∀ q ∈ squarefreeCorrelationModuli (N^4), E q ≤ A/q) →
      (∑ q ∈ squarefreeCorrelationModuli (N^4), E q) ≤
        Y / z^(2*(j+j+1)+R+⌈((2:ℝ)^((1+1)+(j+j)))^2⌉₊) →
      (∑ q ∈ squarefreeCorrelationModuli (N^4), E q) ≤
        Y / z^(2*(j+1)+R+⌈((2:ℝ)^((1+1)+(j+j)))^2⌉₊) →
      (∀ p ∈ P, p.Prime ∧ N^4 < p) →
      (∀ q ∈ squarefreeCorrelationModuli (N^4), ∀ c < q, c.Coprime q →
        |logPrimeResidue P q c - Y / q.totient| ≤ E q) →
      |markedMomentDimensionBlock M j j w χ G J a N P Y L -
        markedMomentDimensionMain M j w χ G J a L| ≤
        ((C₀^(j+j) * (Bo * Real.sqrt Cdo)) / L +
          (Co * ∑ t ∈ Finset.range (j+j+1), (4*C₀)^t) * ((Real.log L)^bo / Real.sqrt L)) +
        ((C₀^j * (Bd * Real.sqrt Cdd)) / L +
          (Cd * C₀^j) * ((Real.log L)^bd / Real.sqrt L)) := by
  classical
  obtain ⟨Co,Bo,Cdo,bo,hCo,hBo,hCdo,hoff⟩ := marked_offdiagonal_vanishing_envelope
    M j j w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs C₀ hC₀
  obtain ⟨Cd,Bd,Cdd,bd,hCd,hBd,hCdd,hdiag⟩ := marked_diagonal_vanishing_envelope
    M j w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs C₀ hC₀
  refine ⟨Co,Bo,Cdo,Cd,Bd,Cdd,bo,bd,hCo,hBo,hCdo,hCd,hBd,hCdd,?_⟩
  filter_upwards [hoff,hdiag] with L ho hd
  intro J a D N P Y A z E R ha hKL hLz hD hDexp hshiftD hshiftO hN hN2 hlog hY hz hlogz hA hAbound hE hpoint hsumO hsumD hP hAP
  let Q := markedEqualDimensionOffPairs J j
  have ho' := ho J Q a D N P Y A z E R ha (marked_equal_off_pairs_subset J j)
    (marked_equal_off_pairs_dims J a j ha) hKL hLz hD hDexp hshiftO hN hN2 hlog hY hz hlogz
    hA hAbound hE hpoint hsumO hP hAP
  have hd' := hd J a D N P Y A z E R ha hKL hLz hD hDexp hshiftD hN hN2 hlog hY hz hlogz
    hA hAbound hE hpoint hsumD hP hAP
  have hd'' : |(∑ S ∈ J.powersetCard j, markedAllPairCorrelation M N w χ G L Y P a (S,S)) -
      markedMomentDimensionMain M j w χ G J a L| ≤
      (C₀^j * (Bd * Real.sqrt Cdd)) / L +
        (Cd * C₀^j) * ((Real.log L)^bd / Real.sqrt L) := by
    simpa only [markedMomentDimensionMain, Finset.erase_eq_of_notMem ha] using hd'
  exact marked_equal_dimension_block_error M j w χ G J a N P Y L _ _ ha ho' hd''

#print axioms marked_equal_dimension_vanishing_envelope
#print axioms marked_equal_dimension_block_error
#print axioms marked_equal_dimension_block_split
#print axioms marked_equal_off_pairs_dims
end PrimeShifts
