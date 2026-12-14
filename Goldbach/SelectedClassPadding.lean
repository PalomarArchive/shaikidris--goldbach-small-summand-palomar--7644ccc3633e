module
public import Goldbach.EvenClassSelection
public import Goldbach.EvenClassPadding
@[expose] public section
namespace GoldbachEvenClasses
open Finset

/-- On at least half the even classes, the surviving original summands can be
padded to m odd offsets with unit complements and the manuscript's size bound. -/
theorem selected_even_classes_have_padded_offsets (W H m : ℕ) [NeZero W] (hW : 2 ∣ W)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p ≤ H ∧ p % 2 = 1)
    (hbudget : 4*(P.card:ℝ)*(W.totient:ℝ)/(W:ℝ) ≤ m) :
    ∃ C : Finset (ZMod W), (W:ℝ)/4 ≤ (C.card:ℝ) ∧
      ∀ a ∈ C, ZMod.castHom hW (ZMod 2) a = 0 ∧
        ∃ S : Finset ℕ, (P.filter (fun (p:ℕ) => IsUnit (a-(p:ZMod W)))) ⊆ S ∧
          S.card = m ∧ ∀ s ∈ S, s < H+(m+1)*W ∧ s % 2 = 1 ∧ IsUnit (a-(s:ZMod W)) := by
  classical
  let E := (Finset.univ : Finset (ZMod W)).filter
    (fun a => ZMod.castHom hW (ZMod 2) a = 0)
  let C := E.filter (fun a =>
    ((P.filter (fun (p:ℕ) => IsUnit (a-(p:ZMod W)))).card:ℝ) ≤
      4*(P.card:ℝ)*(W.totient:ℝ)/(W:ℝ))
  have hodd : ∀ p ∈ P, ZMod.castHom hW (ZMod 2) (p:ZMod W) = 1 := by
    intro p hp
    rw [map_natCast]
    apply (ZMod.natCast_eq_natCast_iff' p 1 2).2
    simpa using (hP p hp).2
  have hhalf : (E.card:ℝ) ≤ 2*(C.card:ℝ) := by
    simpa only [E, C] using even_classes_selected_half_all W hW P (fun p => (p:ZMod W)) hodd
  have hcount : 2*(E.card:ℝ) = W := by
    have hc : E.card = W/2 := by
      exact even_classes_card W hW
    have hc' : E.card*2 = W := by
      rw [hc]
      exact Nat.div_mul_cancel hW
    exact_mod_cast (by omega : 2*E.card = W)
  refine ⟨C,by nlinarith,?_⟩
  intro a ha
  have haE := (Finset.mem_filter.mp ha).1
  have haeven := (Finset.mem_filter.mp haE).2
  have hasize := (Finset.mem_filter.mp ha).2
  let P' := P.filter (fun (p:ℕ) => IsUnit (a-(p:ZMod W)))
  have hsize : P'.card ≤ m := by
    have hh : (P'.card:ℝ) ≤ (m:ℝ) := hasize.trans hbudget
    exact_mod_cast hh
  have hp' : ∀ p ∈ P', p ≤ H ∧ p % 2 = 1 ∧ IsUnit (a-(p:ZMod W)) := by
    intro p hp
    obtain ⟨hpP,hpu⟩ := Finset.mem_filter.mp hp
    exact ⟨(hP p hpP).1, (hP p hpP).2, hpu⟩
  exact ⟨haeven, pad_even_class_offsets W H m hW a haeven P' hsize hp'⟩

#print axioms selected_even_classes_have_padded_offsets
end GoldbachEvenClasses
