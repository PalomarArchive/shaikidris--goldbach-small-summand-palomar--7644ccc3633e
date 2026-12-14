module
public import MomentConditionedMixedDiagonalLimit
public import MomentConditionedMixedActualLimit
public import MomentMarkedTotalPartition
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- A fixed-dimensional pair sum splits into unequal pairs and a diagonal;
the identity applies to any correlation function. -/
theorem generic_marked_dimension_split (J : Finset ℤ) (j k : ℕ)
    (f : Finset ℤ → Finset ℤ → ℝ) :
    (∑ S ∈ J.powerset.filter (fun S => S.card = j),
      ∑ T ∈ J.powerset.filter (fun T => T.card = k), f S T) =
      (∑ p ∈ markedDimensionOffPairs J j k, f p.1 p.2) +
      if j = k then ∑ S ∈ J.powersetCard j, f S S else 0 := by
  classical
  by_cases hjk : j = k
  · subst k
    have hf : J.powerset.filter (fun S => S.card = j) = J.powersetCard j := by
      ext S
      simp only [Finset.mem_filter,Finset.mem_powerset,Finset.mem_powersetCard]
    have hQ : markedDimensionOffPairs J j j =
        ((J.powersetCard j).product (J.powersetCard j)).filter (fun p => p.1 ≠ p.2) := by
      simp [markedDimensionOffPairs,dimensionPairFamily,hf]
    simp only [hf,hQ]
    exact subset_square_sum_split (J.powersetCard j) f
  · have hQ : markedDimensionOffPairs J j k = dimensionPairFamily J j k := by
      apply Finset.filter_eq_self.mpr
      intro p hp
      exact (dimension_pair_family_offdiagonal J j k hjk p hp).2.2
    simp only [ite_eq_right hjk,add_zero,hQ,dimensionPairFamily]
    simp [Finset.product_eq_sprod, Finset.sum_product]

/-- On a good class, the actual marker square splits into fixed-dimensional
unequal pairs and diagonal terms, with no asymptotic assumptions. -/
theorem conditioned_marked_square_split {N M : ℕ} (P : Finset ℕ)
    (J : Finset ℤ) (a : ℤ) (target : ℕ → ℕ) (w χ G : ℝ → ℝ) (L Y ρ : ℝ) (b : ℕ)
    (ha : a ∈ J)
    (hgood : ∀ h ∈ J, shiftGoodInClass (primorial (smallRadiusCutoff L)) b h)
    (htarget : ∀ n ∈ P.filter (fun n => n % primorial (smallRadiusCutoff L) = b),
      (n:ℤ)+a = (target n:ℤ))
    (hp : ∀ n ∈ P.filter (fun n => n % primorial (smallRadiusCutoff L) = b), target n ≠ 0)
    (hGsupport : ∀ d : ℕ, N < d → G (Real.log d / L) = 0)
    (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N) (hχ : ∀ x, ρ ≤ |x| → χ x = 0) :
    (∑ n ∈ P.filter (fun n => n % primorial (smallRadiusCutoff L) = b),
      Real.log n * ((fullPrimeMarker (target n) L G)^2 *
        (simplexDeletedWeight N n M w χ L J a)^2)) /
          (Y/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) =
      (∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
        ∑ p ∈ markedDimensionOffPairs (J.erase a) j k,
          conditionedMarkedAllPair M N w χ G L Y P b a p) +
      ∑ j ∈ Finset.range (M+1), ∑ S ∈ (J.erase a).powersetCard j,
        conditionedMarkedAllPair M N w χ G L Y P b a (S,S) := by
  rw [conditioned_marked_square_by_dimension P J a target w χ G L Y ρ b ha hgood htarget hp hGsupport hL hN hχ]
  simp_rw [generic_marked_dimension_split]
  simp only [Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp [hj]

#print axioms generic_marked_dimension_split
#print axioms conditioned_marked_square_split
end PrimeShifts
