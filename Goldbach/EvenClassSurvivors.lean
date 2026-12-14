module
public import Mathlib
@[expose] public section
namespace GoldbachEvenClasses
open Finset

/-- Translation identifies the residue classes whose shifted complement is a
unit with the units modulo W. -/
theorem shifted_unit_classes_card (W : ℕ) [NeZero W] (p : ZMod W) :
    ((Finset.univ : Finset (ZMod W)).filter (fun a => IsUnit (a-p))).card = W.totient := by
  classical
  have h : ((Finset.univ : Finset (ZMod W)).filter (fun a => IsUnit (a-p))).card =
      (Finset.univ : Finset (ZMod W)ˣ).card := by
    symm
    apply Finset.card_bij (fun (u : (ZMod W)ˣ) _ => (u : ZMod W) + p)
    · intro u hu
      simp only [mem_filter, mem_univ, true_and, add_sub_cancel_right]
      exact u.isUnit
    · intro u hu v hv heq
      apply Units.ext
      exact add_right_cancel heq
    · intro a ha
      have hu : IsUnit (a-p) := (Finset.mem_filter.mp ha).2
      refine ⟨hu.unit, Finset.mem_univ _, ?_⟩
      simp only [IsUnit.unit_spec, sub_add_cancel]
  simpa [ZMod.card_units_eq_totient] using h

/-- For an odd shift and an even modulus, a surviving class has even parity. -/
theorem shifted_unit_class_even (W : ℕ) [NeZero W] (hW : 2 ∣ W)
    (p a : ZMod W) (hp : ZMod.castHom hW (ZMod 2) p = 1)
    (ha : IsUnit (a-p)) : ZMod.castHom hW (ZMod 2) a = 0 := by
  have hu : IsUnit (ZMod.castHom hW (ZMod 2) (a-p)) := ha.map _
  have hunit : ZMod.castHom hW (ZMod 2) (a-p) = 1 := by
    generalize hv : ZMod.castHom hW (ZMod 2) (a-p) = v at hu ⊢
    fin_cases v
    · exact False.elim (hu.ne_zero rfl)
    · rfl
  rw [map_sub, hp] at hunit
  have htwo : (1 : ZMod 2) + 1 = 0 := by decide
  linear_combination hunit + htwo

/-- Counting class-shift incidences in both orders gives the total number of
surviving summands across all even residue classes. -/
theorem even_class_survivor_sum (W : ℕ) [NeZero W] (hW : 2 ∣ W)
    {α : Type*} (P : Finset α) (shift : α → ZMod W)
    (hP : ∀ p ∈ P, ZMod.castHom hW (ZMod 2) (shift p) = 1) :
    (∑ a ∈ (Finset.univ : Finset (ZMod W)).filter
        (fun a => ZMod.castHom hW (ZMod 2) a = 0),
      (P.filter (fun p => IsUnit (a-shift p))).card) = P.card * W.totient := by
  classical
  let C := (Finset.univ : Finset (ZMod W)).filter
    (fun a => ZMod.castHom hW (ZMod 2) a = 0)
  change (∑ a ∈ C, (P.filter (fun p => IsUnit (a-shift p))).card) = _
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ p ∈ P, ((Finset.univ : Finset (ZMod W)).filter
        (fun a => IsUnit (a-shift p))).card := by
      apply Finset.sum_congr rfl
      intro p hp
      have hc : C.filter (fun a => IsUnit (a-shift p)) =
          (Finset.univ : Finset (ZMod W)).filter (fun a => IsUnit (a-shift p)) := by
        ext a
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨shifted_unit_class_even W hW (shift p) a (hP p hp) h,h⟩⟩
      simpa only [Finset.card_eq_sum_ones, Finset.sum_filter] using congrArg Finset.card hc
    _ = P.card * W.totient := by
      simp only [shifted_unit_classes_card, Finset.sum_const, nsmul_eq_mul]
      simp
  all_goals simp

#print axioms shifted_unit_classes_card
#print axioms shifted_unit_class_even
#print axioms even_class_survivor_sum
end GoldbachEvenClasses
