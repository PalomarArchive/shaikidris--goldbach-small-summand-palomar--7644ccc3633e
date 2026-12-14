module
public import MomentMixedMultiplicity
public import MomentDiagonalKernel
@[expose] public section
namespace PrimeShifts
open Finset

/-- For a diagonal deleted list, the marker occupies its own repeated pair. -/
theorem marked_diagonal_marker_block {j : ℕ} (a : ℤ) (f : Fin j → ℤ)
    (hf : Function.Injective f) (ha : ∀ i, f i ≠ a) :
    coordinateShiftBlock (Fin.append (fun _ : Fin (1+1) => a) (Fin.append f f)) a =
      {Fin.castAdd (j+j) (0 : Fin (1+1)), Fin.castAdd (j+j) (1 : Fin (1+1))} := by
  classical
  have hne : Fin.castAdd (j+j) (0 : Fin (1+1)) ≠ Fin.castAdd (j+j) (1 : Fin (1+1)) := by
    intro he
    have hh := (Fin.castAdd_injective (1+1) (j+j)) he
    have hh' := congrArg Fin.val hh
    simp at hh'
  have hsub : ({Fin.castAdd (j+j) (0 : Fin (1+1)), Fin.castAdd (j+j) (1 : Fin (1+1))} : Finset (Fin ((1+1)+(j+j)))) ⊆
      coordinateShiftBlock (Fin.append (fun _ : Fin (1+1) => a) (Fin.append f f)) a := by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl <;> simp [coordinateShiftBlock]
  symm
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_pair hne]
  exact marked_shift_block_card_le_two a f f hf hf ha ha a

/-- Every shift in the diagonal deleted list forms the corresponding pair. -/
theorem marked_diagonal_list_block {j : ℕ} (a : ℤ) (f : Fin j → ℤ)
    (hf : Function.Injective f) (ha : ∀ i, f i ≠ a) (i : Fin j) :
    coordinateShiftBlock (Fin.append (fun _ : Fin (1+1) => a) (Fin.append f f)) (f i) =
      {Fin.natAdd (1+1) (Fin.castAdd j i), Fin.natAdd (1+1) (Fin.natAdd j i)} := by
  classical
  have hne : Fin.natAdd (1+1) (Fin.castAdd j i) ≠ Fin.natAdd (1+1) (Fin.natAdd j i) := by
    intro he
    have hh := (Fin.natAdd_injective (j+j) (1+1)) he
    have hv := congrArg Fin.val hh
    simp only [Fin.val_castAdd,Fin.val_natAdd] at hv
    have hi := i.isLt
    omega
  have hsub : ({Fin.natAdd (1+1) (Fin.castAdd j i), Fin.natAdd (1+1) (Fin.natAdd j i)} : Finset (Fin ((1+1)+(j+j)))) ⊆
      coordinateShiftBlock (Fin.append (fun _ : Fin (1+1) => a) (Fin.append f f)) (f i) := by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl
    · simp only [coordinateShiftBlock, mem_filter, mem_univ, true_and, Fin.append_right, Fin.append_left]
    · simp only [coordinateShiftBlock, mem_filter, mem_univ, true_and, Fin.append_right]
  symm
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_pair hne]
  exact marked_shift_block_card_le_two a f f hf hf ha ha (f i)

/-- The diagonal kernel is one marked pair times one pair for each
remaining shift. -/
theorem marked_diagonal_kernel_factor {j : ℕ} (a : ℤ) (f : Fin j → ℤ)
    (hf : Function.Injective f) (ha : ∀ i, f i ≠ a) (y : Fin ((1+1)+(j+j)) → ℝ) :
    repeatedCoordinateKernel (Fin.append (fun _ : Fin (1+1) => a) (Fin.append f f)) y =
      pairFrequency (Fin.castAdd (j+j) (0 : Fin (1+1))) (Fin.castAdd (j+j) (1 : Fin (1+1))) y *
      ∏ i : Fin j, pairFrequency (Fin.natAdd (1+1) (Fin.castAdd j i)) (Fin.natAdd (1+1) (Fin.natAdd j i)) y := by
  classical
  have hvalues : shiftValues (Fin.append (fun _ : Fin (1+1) => a) (Fin.append f f)) = insert a (Finset.univ.image f) := by
    ext b
    simp only [shiftValues, mem_image, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨q,hq⟩
      induction q using Fin.addCases with
      | left q =>
        left
        simpa only [Fin.append_left] using hq.symm
      | right q =>
        simp only [Fin.append_right] at hq
        induction q using Fin.addCases with
        | left q => right; exact ⟨q,by simpa only [Fin.append_left] using hq⟩
        | right q => right; exact ⟨q,by simpa only [Fin.append_right] using hq⟩
    · rintro (rfl | ⟨i,hi⟩)
      · exact ⟨Fin.castAdd (j+j) (0 : Fin (1+1)), by simp⟩
      · exact ⟨Fin.natAdd (1+1) (Fin.castAdd j i), by simpa only [Fin.append_right,Fin.append_left] using hi⟩
  have haimage : a ∉ Finset.univ.image f := by
    simp only [mem_image,mem_univ,true_and,not_exists]
    exact fun i hi => ha i hi
  rw [light_repeatedCoordinateKernel_grouped, hvalues, Finset.prod_insert haimage]
  have hmark : Fin.castAdd (j+j) (0 : Fin (1+1)) ≠ Fin.castAdd (j+j) (1 : Fin (1+1)) := by
    intro he
    have hh := (Fin.castAdd_injective (1+1) (j+j)) he
    have hh' := congrArg Fin.val hh
    simp at hh'
  rw [marked_diagonal_marker_block a f hf ha, lightMomentBlockKernel_pair _ _ hmark]
  congr 1
  rw [Finset.prod_image]
  · apply Finset.prod_congr rfl
    intro i hi
    have hne : Fin.natAdd (1+1) (Fin.castAdd j i) ≠ Fin.natAdd (1+1) (Fin.natAdd j i) := by
      intro he
      have hh := (Fin.natAdd_injective (j+j) (1+1)) he
      have hv := congrArg Fin.val hh
      simp only [Fin.val_castAdd,Fin.val_natAdd] at hv
      have hi := i.isLt
      omega
    rw [marked_diagonal_list_block a f hf ha i, lightMomentBlockKernel_pair _ _ hne]
    rfl
  · intro i hi q hq heq
    exact hf heq

#print axioms marked_diagonal_kernel_factor
#print axioms marked_diagonal_marker_block
#print axioms marked_diagonal_list_block
end PrimeShifts
