module
public import MomentConditionedDimensions
public import MomentConditionedAggregate
public import MomentConditionedDiagonalBound
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

noncomputable def conditionedOffBlock (M j k : ℕ) (w χ : ℝ → ℝ)
    (J : Finset ℤ) (N : ℕ) (P : Finset ℕ) (Y L : ℝ) (b : ℕ) : ℝ := by
  classical
  exact ∑ p ∈ ((J.powerset.filter (fun S => S.card = j)).product
    (J.powerset.filter (fun T => T.card = k))).filter (fun p => p.1 ≠ p.2),
      conditionedFixedCorrelation M j k w χ L (N*N) P Y b p.1 p.2

noncomputable def conditionedDiagBlock (M j : ℕ) (w χ : ℝ → ℝ)
    (J : Finset ℤ) (N : ℕ) (P : Finset ℕ) (Y L : ℝ) (b : ℕ) : ℝ :=
  ∑ S ∈ J.powersetCard j, conditionedFixedCorrelation M j j w χ L (N*N) P Y b S S

noncomputable def conditionedClassMain (M j : ℕ) (w χ : ℝ → ℝ)
    (J : Finset ℤ) (L : ℝ) : ℝ :=
  let W := primorial (smallRadiusCutoff L)
  let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
  (J.card.choose j:ℝ) * d^j *
    (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
      (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ)

/-- Each conditioned dimension block is its unequal-pair part plus the
diagonal part when the two dimensions match. -/
theorem conditioned_dimension_block_split (M j k : ℕ) (w χ : ℝ → ℝ)
    (J : Finset ℤ) (N : ℕ) (P : Finset ℕ) (Y L : ℝ) (b : ℕ) :
    (∑ S ∈ J.powerset.filter (fun S => S.card = j),
      ∑ T ∈ J.powerset.filter (fun T => T.card = k),
        conditionedFixedCorrelation M j k w χ L (N*N) P Y b S T) =
      conditionedOffBlock M j k w χ J N P Y L b +
        if j = k then conditionedDiagBlock M j w χ J N P Y L b else 0 := by
  classical
  by_cases he : j = k
  · subst k
    simp only [↓reduceIte]
    have hfilter : J.powerset.filter (fun S => S.card = j) = J.powersetCard j := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    have hh := subset_square_sum_split (J.powersetCard j)
      (conditionedFixedCorrelation M j j w χ L (N*N) P Y b)
    simpa only [hfilter, conditionedOffBlock, conditionedDiagBlock] using hh
  · simp only [he, ite_false, add_zero]
    let A := J.powerset.filter (fun S => S.card = j)
    let B := J.powerset.filter (fun T => T.card = k)
    have hall : (A.product B).filter (fun p => p.1 ≠ p.2) = A.product B := by
      apply Finset.filter_eq_self.mpr
      intro p hp
      have ⟨hs,ht⟩ := Finset.mem_product.mp hp
      have hs' := (Finset.mem_filter.mp hs).2
      have ht' := (Finset.mem_filter.mp ht).2
      intro hp'
      exact he (hs'.symm.trans (hp' ▸ ht'))
    dsimp [conditionedOffBlock]
    change (∑ S ∈ A, ∑ T ∈ B, conditionedFixedCorrelation M j k w χ L (N*N) P Y b S T) =
      ∑ p ∈ (A.product B).filter (fun p => p.1 ≠ p.2),
        conditionedFixedCorrelation M j k w χ L (N*N) P Y b p.1 p.2
    rw [hall, Finset.product_eq_sprod, Finset.sum_product]

/-- The exact conditioned moment converges to the class main term when the
finite collection of diagonal errors and unequal-pair blocks vanish. -/
theorem conditioned_second_moment_of_block_limits
    (M : ℕ) (w χ : ℝ → ℝ) (ρ : ℝ)
    (J : ℝ → Finset ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ)
    (Y : ℝ → ℝ) (b : ℝ → ℕ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hbase : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ a ∈ J L, shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L) a) ∧
      (∀ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
        ∀ a ∈ J L, (n:ℤ)+a ≠ 0))
    (hdiag : ∀ j ≤ M, Tendsto (fun L : ℝ =>
      conditionedDiagBlock M j w χ (J L) (N L) (P L) (Y L) L (b L) -
        conditionedClassMain M j w χ (J L) L) atTop (𝓝 0))
    (hoff : ∀ j ≤ M, ∀ k ≤ M, Tendsto (fun L : ℝ =>
      conditionedOffBlock M j k w χ (J L) (N L) (P L) (Y L) L (b L)) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ =>
      (∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
        Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) /
          (Y L / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) -
      ∑ j ∈ Finset.range (M+1), conditionedClassMain M j w χ (J L) L) atTop (𝓝 0) := by
  classical
  have hdiagSum : Tendsto (fun L : ℝ => ∑ j ∈ Finset.range (M+1),
      (conditionedDiagBlock M j w χ (J L) (N L) (P L) (Y L) L (b L) -
        conditionedClassMain M j w χ (J L) L)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (M+1)) (fun j hj =>
      hdiag j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have hoffSum : Tendsto (fun L : ℝ => ∑ j ∈ Finset.range (M+1),
      ∑ k ∈ Finset.range (M+1), conditionedOffBlock M j k w χ (J L) (N L) (P L) (Y L) L (b L))
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (M+1)) (fun j hj =>
      tendsto_finsetSum (Finset.range (M+1)) (fun k hk =>
        hoff j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
          k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))))
  have htotal := hoffSum.add hdiagSum
  simp only [zero_add] at htotal
  apply htotal.congr'
  filter_upwards [hbase] with L ⟨hL,hN,hgood,hnz⟩
  have hmoment := conditioned_second_moment_by_dimension (M := M) (P L) (J L) w χ L ρ (Y L) (b L) hL hN hcut hgood hnz
  rw [hmoment]
  simp_rw [conditioned_dimension_block_split]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hsum (j : ℕ) (hj : j ∈ Finset.range (M+1)) :
      (∑ k ∈ Finset.range (M+1), if j = k then
        conditionedDiagBlock M j w χ (J L) (N L) (P L) (Y L) L (b L) else 0) =
        conditionedDiagBlock M j w χ (J L) (N L) (P L) (Y L) L (b L) := by
    simp [hj]
  have hsumall : (∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
      if j = k then conditionedDiagBlock M j w χ (J L) (N L) (P L) (Y L) L (b L) else 0) =
      ∑ j ∈ Finset.range (M+1), conditionedDiagBlock M j w χ (J L) (N L) (P L) (Y L) L (b L) := by
    apply Finset.sum_congr rfl
    exact hsum
  rw [hsumall]
  ring

#print axioms conditioned_dimension_block_split
#print axioms conditioned_second_moment_of_block_limits
end PrimeShifts
