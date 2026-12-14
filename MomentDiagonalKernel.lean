module
public import MomentActualOffDiagonal
@[expose] public section
namespace PrimeShifts
open Finset

/-- Under an injective shift list, each diagonal block has the two copies of
one coordinate and no others. -/
theorem diagonal_shift_block {j : ℕ} (h : Fin j → ℤ) (hh : Function.Injective h) (i : Fin j) :
    coordinateShiftBlock (Fin.append h h) (h i) = {Fin.castAdd j i, Fin.natAdd j i} := by
  classical
  have hne : Fin.castAdd j i ≠ Fin.natAdd j i := by
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    have hi := i.isLt
    omega
  have hs : ({Fin.castAdd j i, Fin.natAdd j i} : Finset (Fin (j+j))) ⊆
      coordinateShiftBlock (Fin.append h h) (h i) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp only [coordinateShiftBlock, mem_filter, mem_univ, true_and]
      exact Fin.append_left h h i
    · simp only [coordinateShiftBlock, mem_filter, mem_univ, true_and]
      exact Fin.append_right h h i
  have hu := appendedShiftBlock_card_le_two_light h h hh hh (h i)
  symm
  apply Finset.eq_of_subset_of_card_le hs
  have hc : ({Fin.castAdd j i, Fin.natAdd j i} : Finset (Fin (j+j))).card = 2 := Finset.card_pair hne
  rw [hc]
  exact hu

/-- The diagonal repeated-coordinate kernel factors into one pair kernel
per original shift. -/
theorem diagonal_kernel_factor {j : ℕ} (h : Fin j → ℤ) (hh : Function.Injective h)
    (y : Fin (j+j) → ℝ) :
    repeatedCoordinateKernel (Fin.append h h) y =
      ∏ i : Fin j, pairFrequency (Fin.castAdd j i) (Fin.natAdd j i) y := by
  classical
  have hvalues : shiftValues (Fin.append h h) = Finset.univ.image h := by
    ext a
    simp only [shiftValues, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i,hi⟩
      induction i using Fin.addCases with
      | left i =>
        change Fin.append h h (Fin.castAdd j i) = a at hi
        rw [Fin.append_left] at hi
        exact ⟨i,hi⟩
      | right i =>
        change Fin.append h h (Fin.natAdd j i) = a at hi
        rw [Fin.append_right] at hi
        exact ⟨i,hi⟩
    · rintro ⟨i,hi⟩
      exact ⟨Fin.castAdd j i, by simpa using hi⟩
  rw [light_repeatedCoordinateKernel_grouped, hvalues, Finset.prod_image]
  · apply Finset.prod_congr rfl
    intro i hi
    have hne : Fin.castAdd j i ≠ Fin.natAdd j i := by
      intro he
      have hv := congrArg Fin.val he
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      have hi := i.isLt
      omega
    rw [diagonal_shift_block h hh i, lightMomentBlockKernel_pair _ _ hne]
    rfl
  · intro i hi q hq heq
    exact hh heq

/-- The diagonal factorization for the actual canonical enumeration of a subset. -/
theorem diagonal_ordered_subset_kernel_factor (S : Finset ℤ) {j : ℕ}
    (hs : S.card = j) (y : Fin (j+j) → ℝ) :
    repeatedCoordinateKernel (Fin.append (S.orderEmbOfFin hs) (S.orderEmbOfFin hs)) y =
      ∏ i : Fin j, pairFrequency (Fin.castAdd j i) (Fin.natAdd j i) y :=
  diagonal_kernel_factor (S.orderEmbOfFin hs) (S.orderEmbOfFin hs).injective y

#print axioms diagonal_ordered_subset_kernel_factor

#print axioms diagonal_shift_block
#print axioms diagonal_kernel_factor
end PrimeShifts
