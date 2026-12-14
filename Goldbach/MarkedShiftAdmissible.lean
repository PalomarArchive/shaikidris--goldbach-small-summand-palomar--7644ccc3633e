module
public import Goldbach.MarkedBlockLimits
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- Marker and subset coordinates inherit nonzero and radius bounds from
the containing shift set, uniformly in both subset dimensions. -/
theorem marked_appended_subset_shifts_bounded (J : Finset ℤ) (a D : ℤ) (j k : ℕ)
    (ha : a ∈ J) (hshift : ∀ x ∈ J, x ≠ 0 ∧ |x| ≤ D)
    (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = k)
    (hS : S ⊆ J.erase a) (hT : T ⊆ J.erase a) :
    (∀ i, (Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht))) i ≠ 0) ∧
    (∀ i, |(Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht))) i| ≤ D) := by
  classical
  let h := Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht))
  have hmem : ∀ i, h i ∈ J := by
    intro i
    have hi : h i ∈ shiftValues h := by
      simp only [shiftValues,Finset.mem_image,Finset.mem_univ,true_and]
      exact ⟨i,rfl⟩
    have he : shiftValues h = insert a (S ∪ T) :=
      marked_shiftValues_eq_insert_union a S T hs ht
    rw [he] at hi
    rcases Finset.mem_insert.mp hi with hi | hi
    · simpa only [hi] using ha
    · rcases Finset.mem_union.mp hi with hi | hi
      · exact Finset.erase_subset _ _ (hS hi)
      · exact Finset.erase_subset _ _ (hT hi)
  exact ⟨fun i => (hshift _ (hmem i)).1, fun i => (hshift _ (hmem i)).2⟩

#print axioms marked_appended_subset_shifts_bounded
end GoldbachEvenClasses
