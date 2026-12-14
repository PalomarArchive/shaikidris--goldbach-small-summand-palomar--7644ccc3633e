module
public import EulerZeroSource
@[expose] public section

namespace PrimeShifts
open Finset

/-- The number of residue classes occupied by the origin and the shifts. -/
noncomputable def paperResidueCount (m : ℕ) (h : Fin m → ℤ) (p : ℕ) : ℕ :=
  ((paperShiftSet h).image (fun a => a % (p : ℤ))).card

/-- The origin contributes exactly one residue beyond the occupied nonzero
residue classes, even when shifts collide with zero. -/
theorem paperResidueCount_eq_nonzero_add_one (m : ℕ) (h : Fin m → ℤ) (p : ℕ) :
    paperResidueCount m h p = (occupiedNonzeroResidues h p).card + 1 := by
  classical
  have hset : (paperShiftSet h).image (fun a => a % (p : ℤ)) =
      insert 0 (occupiedNonzeroResidues h p) := by
    ext a
    simp [paperShiftSet, occupiedNonzeroResidues, shiftValues, Finset.image_image]
  unfold paperResidueCount
  rw [hset, Finset.card_insert_of_notMem]
  simp [occupiedNonzeroResidues]

/-- The origin is an extra element of the shift set when all shifts are nonzero. -/
theorem paperShiftSet_card (m : ℕ) (h : Fin m → ℤ) (hshift : ∀ i, h i ≠ 0) :
    (paperShiftSet h).card = (shiftValues h).card + 1 := by
  classical
  have hnot : (0 : ℤ) ∉ shiftValues h := by
    intro hzero
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hzero
    exact hshift i hi
  simpa only [paperShiftSet, shiftValues] using
    Finset.card_insert_of_notMem hnot

/-- The zero-frequency local quotient is exactly the paper's singular-series
factor indexed by the occupied residue count and distinct-shift count. -/
theorem paperPrimeFactor_zero_counts (m : ℕ) (h : Fin m → ℤ) (p : ℕ)
    (hshift : ∀ i, h i ≠ 0) (hp : p.Prime) :
    paperPrimeFactor m h (fun _ => 0) p =
      (1 - (paperResidueCount m h p : ℂ) / ((p : ℝ) : ℂ)) /
        (1 - 1 / ((p : ℝ) : ℂ)) ^ (paperShiftSet h).card := by
  rw [paperPrimeFactor_zero m h p hp, paperShiftSet_card m h hshift]
  have hr : (((occupiedNonzeroResidues h p).card : ℂ) + 1) =
      (paperResidueCount m h p : ℂ) := by
    rw [paperResidueCount_eq_nonzero_add_one]
    push_cast
    rfl
  rw [hr]

#print axioms paperResidueCount_eq_nonzero_add_one
#print axioms paperShiftSet_card
#print axioms paperPrimeFactor_zero_counts
end PrimeShifts
