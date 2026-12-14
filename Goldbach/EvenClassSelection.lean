module
public import Goldbach.EvenClassSurvivors
@[expose] public section
namespace GoldbachEvenClasses
open Finset

/-- An even modulus has exactly half of its residue classes of even parity. -/
theorem even_classes_card (W : ℕ) [NeZero W] (hW : 2 ∣ W) :
    ((Finset.univ : Finset (ZMod W)).filter
      (fun a => ZMod.castHom hW (ZMod 2) a = 0)).card = W/2 := by
  classical
  let f : ZMod W →+ ZMod 2 := (ZMod.castHom hW (ZMod 2)).toAddMonoidHom
  have hs : Function.Surjective f := ZMod.castHom_surjective hW
  have hm := AddSubgroup.card_ker_mul_card_of_surjective hs
  have hk : Nat.card f.ker = ((Finset.univ : Finset (ZMod W)).filter
      (fun a => ZMod.castHom hW (ZMod 2) a = 0)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  rw [hk] at hm
  have h2 : Nat.card (ZMod 2) = 2 := by simp
  have hcard : Nat.card (ZMod W) = W := by simp
  rw [h2, hcard] at hm
  omega

/-- A finite nonnegative score with mean at most B/2 is at most B on at
least half the points. -/
theorem half_below_twice_mean {α : Type*} (C : Finset α) (f : α → ℝ)
    (B : ℝ) (hB : 0 < B) (hf : ∀ x ∈ C, 0 ≤ f x)
    (hmean : ∑ x ∈ C, f x ≤ (C.card:ℝ)*(B/2)) :
    (C.card:ℝ) ≤ 2*((C.filter (fun x => f x ≤ B)).card:ℝ) := by
  classical
  let good := C.filter (fun x => f x ≤ B)
  let bad := C.filter (fun x => ¬ f x ≤ B)
  have hcard : (good.card:ℝ)+(bad.card:ℝ) = (C.card:ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := C) (fun x => f x ≤ B)
  have hbadlo : (bad.card:ℝ)*B ≤ ∑ x ∈ bad, f x := by
    calc (bad.card:ℝ)*B = ∑ _x ∈ bad, B := by simp
      _ ≤ ∑ x ∈ bad, f x := by
        apply Finset.sum_le_sum
        intro x hx
        exact (lt_of_not_ge (Finset.mem_filter.mp hx).2).le
  have hbadhi : ∑ x ∈ bad, f x ≤ ∑ x ∈ C, f x := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro x hx hnot
    exact hf x hx
  have hprod : 0 ≤ B*(2*(good.card:ℝ)-(C.card:ℝ)) := by nlinarith
  have hh : 0 ≤ 2*(good.card:ℝ)-(C.card:ℝ) :=
    nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hprod) hB
  dsimp [good] at hh
  linarith

/-- At least half the even classes retain at most twice the exact average
number of summands. This version allows distinct summands to share a residue. -/
theorem even_classes_selected_half (W : ℕ) [NeZero W] (hW : 2 ∣ W)
    {α : Type*} (P : Finset α) (hPne : P.Nonempty) (shift : α → ZMod W)
    (hP : ∀ p ∈ P, ZMod.castHom hW (ZMod 2) (shift p) = 1) :
    let C := (Finset.univ : Finset (ZMod W)).filter
      (fun a => ZMod.castHom hW (ZMod 2) a = 0)
    (C.card:ℝ) ≤ 2*((C.filter (fun a =>
      ((P.filter (fun p => IsUnit (a-shift p))).card:ℝ) ≤
        4*(P.card:ℝ)*(W.totient:ℝ)/(W:ℝ))).card:ℝ) := by
  classical
  intro C
  let f : ZMod W → ℝ := fun a => ((P.filter (fun p => IsUnit (a-shift p))).card:ℝ)
  let B : ℝ := 4*(P.card:ℝ)*(W.totient:ℝ)/(W:ℝ)
  have hw : (0:ℝ) < W := by exact_mod_cast NeZero.pos W
  have hp : (0:ℝ) < P.card := by exact_mod_cast P.card_pos.mpr hPne
  have ht : (0:ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos W)
  have hb : 0 < B := by dsimp [B]; positivity
  have hcard : 2*(C.card:ℝ) = W := by
    have hc : C.card * 2 = W := by
      change ((Finset.univ : Finset (ZMod W)).filter
        (fun a => ZMod.castHom hW (ZMod 2) a = 0)).card * 2 = W
      rw [even_classes_card W hW]
      exact Nat.div_mul_cancel hW
    exact_mod_cast (by omega : 2*C.card = W)
  have hsum : (∑ a ∈ C, f a) = (P.card:ℝ)*(W.totient:ℝ) := by
    dsimp [C, f]
    exact_mod_cast even_class_survivor_sum W hW P shift hP
  have hm : ∑ a ∈ C, f a ≤ (C.card:ℝ)*(B/2) := by
    rw [hsum]
    dsimp [B]
    field_simp
    nlinarith
  simpa only [f, B] using half_below_twice_mean C f B hb (by intro x hx; positivity) hm

/-- The half-class selection also holds for the empty list. -/
theorem even_classes_selected_half_all (W : ℕ) [NeZero W] (hW : 2 ∣ W)
    {α : Type*} (P : Finset α) (shift : α → ZMod W)
    (hP : ∀ p ∈ P, ZMod.castHom hW (ZMod 2) (shift p) = 1) :
    let C := (Finset.univ : Finset (ZMod W)).filter
      (fun a => ZMod.castHom hW (ZMod 2) a = 0)
    (C.card:ℝ) ≤ 2*((C.filter (fun a =>
      ((P.filter (fun p => IsUnit (a-shift p))).card:ℝ) ≤
        4*(P.card:ℝ)*(W.totient:ℝ)/(W:ℝ))).card:ℝ) := by
  classical
  by_cases hp : P.Nonempty
  · exact even_classes_selected_half W hW P hp shift hP
  · have he : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hp
    subst P
    simp
    nlinarith [show (0:ℝ) ≤ (((Finset.univ : Finset (ZMod W)).filter
      (fun a => ZMod.castHom hW (ZMod 2) a = 0)).card:ℝ) by positivity]

#print axioms even_classes_card
#print axioms even_classes_selected_half
#print axioms even_classes_selected_half_all
end GoldbachEvenClasses
