module
public import MomentConditionedMixedAssemblyLimit
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The actual unequal-pair family and all of its marked coordinates inherit
nonzero and radius bounds from the full shift list. -/
theorem marked_off_pairs_admissible (J : Finset ℤ) (a D : ℤ) (j k : ℕ)
    (ha : a ∈ J) (hshift : ∀ x ∈ J, x ≠ 0 ∧ |x| ≤ D) :
    let Q := markedDimensionOffPairs (J.erase a) j k
    Q ⊆ J.powerset.product J.powerset ∧
    (∀ p ∈ Q, p.1.card = j ∧ p.2.card = k ∧ a ∉ p.1 ∧ a ∉ p.2 ∧ p.1 ≠ p.2) ∧
    (∀ p ∈ Q, (∀ t, markedPairShift j k a p t ≠ 0) ∧
      (∀ t, |markedPairShift j k a p t| ≤ D)) := by
  classical
  let Q := markedDimensionOffPairs (J.erase a) j k
  have hinfo : ∀ p ∈ Q, p.1 ⊆ J.erase a ∧ p.2 ⊆ J.erase a ∧
      p.1.card = j ∧ p.2.card = k ∧ p.1 ≠ p.2 := by
    intro p hp
    have hp' : p ∈ (dimensionPairFamily (J.erase a) j k).filter (fun p => p.1 ≠ p.2) := hp
    obtain ⟨hp',hne⟩ := Finset.mem_filter.mp hp'
    obtain ⟨hS,hT⟩ := Finset.mem_product.mp hp'
    obtain ⟨hS,hs⟩ := Finset.mem_filter.mp hS
    obtain ⟨hT,ht⟩ := Finset.mem_filter.mp hT
    exact ⟨Finset.mem_powerset.mp hS,Finset.mem_powerset.mp hT,hs,ht,hne⟩
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨hS,hT,_,_,_⟩ := hinfo p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (hS.trans (Finset.erase_subset _ _)),
      Finset.mem_powerset.mpr (hT.trans (Finset.erase_subset _ _))⟩
  · intro p hp
    obtain ⟨hS,hT,hs,ht,hne⟩ := hinfo p hp
    exact ⟨hs,ht,fun h => (Finset.notMem_erase a J) (hS h),
      fun h => (Finset.notMem_erase a J) (hT h),hne⟩
  · intro p hp
    obtain ⟨hS,hT,hs,ht,hne⟩ := hinfo p hp
    have hmem : ∀ t, markedPairShift j k a p t ∈ J := by
      intro t
      have hi : markedPairShift j k a p t ∈ shiftValues (markedPairShift j k a p) := by
        simp only [shiftValues,Finset.mem_image,Finset.mem_univ,true_and]
        exact ⟨t,rfl⟩
      have he : shiftValues (markedPairShift j k a p) = insert a (p.1 ∪ p.2) := by
        simpa only [markedPairShift,dite_eq_left hs,dite_eq_left ht] using
          marked_shiftValues_eq_insert_union a p.1 p.2 hs ht
      rw [he] at hi
      rcases Finset.mem_insert.mp hi with hi | hi
      · simpa only [hi] using ha
      · rcases Finset.mem_union.mp hi with hi | hi
        · exact Finset.erase_subset _ _ (hS hi)
        · exact Finset.erase_subset _ _ (hT hi)
    exact ⟨fun t => (hshift _ (hmem t)).1,fun t => (hshift _ (hmem t)).2⟩

/-- Diagonal marked coordinates inherit the same bounds, including when
the subset size is zero. -/
theorem marked_diagonal_subsets_admissible (J : Finset ℤ) (a D : ℤ) (j : ℕ)
    (ha : a ∈ J) (hshift : ∀ x ∈ J, x ≠ 0 ∧ |x| ≤ D) :
    ∀ S ∈ (J.erase a).powersetCard j,
      (∀ i, markedShift a (markedSubsetList j S) i ≠ 0) ∧
      (∀ i, |markedShift a (markedSubsetList j S) i| ≤ D) := by
  classical
  intro S hS
  obtain ⟨hS,hs⟩ := Finset.mem_powersetCard.mp hS
  have hmem : ∀ i, markedShift a (markedSubsetList j S) i ∈ J := by
    intro i
    have hi : markedShift a (markedSubsetList j S) i ∈ shiftValues (markedShift a (markedSubsetList j S)) := by
      simp only [shiftValues,Finset.mem_image,Finset.mem_univ,true_and]
      exact ⟨i,rfl⟩
    have he : shiftValues (markedShift a (markedSubsetList j S)) = insert a S := by
      have hh := marked_shiftValues_eq_insert_union a S S hs hs
      simpa only [markedShift,markedSubsetList,dite_eq_left hs,dite_true,Finset.union_self] using hh
    rw [he] at hi
    rcases Finset.mem_insert.mp hi with hi | hi
    · simpa only [hi] using ha
    · exact Finset.erase_subset _ _ (hS hi)
  exact ⟨fun i => (hshift _ (hmem i)).1, fun i => (hshift _ (hmem i)).2⟩

#print axioms marked_off_pairs_admissible
#print axioms marked_diagonal_subsets_admissible
end PrimeShifts
