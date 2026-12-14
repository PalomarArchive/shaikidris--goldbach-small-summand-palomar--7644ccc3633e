module
public import Goldbach.SelectedClassPadding
@[expose] public section
namespace GoldbachEvenClasses
open Finset

/-- The manuscript's ceiling budget covers twice the mean number of
survivors when the original list has size at most C L. -/
theorem manuscript_padding_budget (W : ℕ) [NeZero W] (P : Finset ℕ)
    (C L : ℝ) (hC : 0 ≤ C) (hL : 0 < L) (hP : (P.card:ℝ) ≤ C*L) :
    4*(P.card:ℝ)*(W.totient:ℝ)/(W:ℝ) ≤
      (⌈4*(C+1)/(((W:ℝ)/(W.totient:ℝ))/L)⌉₊:ℝ) := by
  have hw : (0:ℝ) < W := by exact_mod_cast NeZero.pos W
  have ht : (0:ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos W)
  have hbound : 4*(P.card:ℝ)*(W.totient:ℝ)/(W:ℝ) ≤
      4*(C+1)*L*(W.totient:ℝ)/(W:ℝ) := by
    apply div_le_div_of_nonneg_right _ hw.le
    nlinarith
  have hid : 4*(C+1)/(((W:ℝ)/(W.totient:ℝ))/L) =
      4*(C+1)*L*(W.totient:ℝ)/(W:ℝ) := by
    field_simp
  rw [← hid] at hbound
  exact hbound.trans (Nat.le_ceil _)

/-- At the manuscript's chosen m, at least half of all even classes have the
required fixed-size padded set of offsets. -/
theorem manuscript_selected_padded_classes (W H : ℕ) [NeZero W] (hW : 2 ∣ W)
    (P : Finset ℕ) (hPodd : ∀ p ∈ P, p ≤ H ∧ p % 2 = 1)
    (C L : ℝ) (hC : 0 ≤ C) (hL : 0 < L) (hP : (P.card:ℝ) ≤ C*L) :
    let m := ⌈4*(C+1)/(((W:ℝ)/(W.totient:ℝ))/L)⌉₊
    ∃ A : Finset (ZMod W), (W:ℝ)/4 ≤ (A.card:ℝ) ∧
      ∀ a ∈ A, ZMod.castHom hW (ZMod 2) a = 0 ∧
        ∃ S : Finset ℕ, (P.filter (fun (p:ℕ) => IsUnit (a-(p:ZMod W)))) ⊆ S ∧
          S.card = m ∧ ∀ s ∈ S, s < H+(m+1)*W ∧ s % 2 = 1 ∧ IsUnit (a-(s:ZMod W)) := by
  intro m
  exact selected_even_classes_have_padded_offsets W H m hW P hPodd
    (manuscript_padding_budget W P C L hC hL hP)

#print axioms manuscript_padding_budget
#print axioms manuscript_selected_padded_classes
end GoldbachEvenClasses
