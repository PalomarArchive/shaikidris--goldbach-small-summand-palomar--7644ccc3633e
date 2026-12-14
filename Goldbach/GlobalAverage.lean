module
public import Goldbach.ClassAveraging
public import Goldbach.ConditionedIntegerCounting
@[expose] public section
namespace GoldbachEvenClasses
open Finset

/-- Class-level fractions on at least W/4 even classes give at least δ/8
of all endpoints as even points satisfying the predicate, provided Y ≥ 2W. -/
theorem even_classes_global_count (W X Y : ℕ) [NeZero W] (hW : 2 ∣ W)
    (hY : 2*W ≤ Y) (A : Finset (ZMod W)) (δ : ℝ) (hδ : 0 ≤ δ)
    (hA : (W:ℝ)/4 ≤ (A.card:ℝ))
    (P : ℕ → Prop) [DecidablePred P]
    (hclasses : ∀ a ∈ A, a.val % 2 = 0 ∧
      let B := (Finset.Ioc X (X+Y)).filter (fun n => n % W = a.val)
      δ ≤ ((B.filter P).card:ℝ)/(B.card:ℝ)) :
    δ*(Y:ℝ)/8 ≤ (((Finset.Ioc X (X+Y)).filter (fun n => n % 2 = 0 ∧ P n)).card:ℝ) := by
  classical
  let B := Finset.Ioc X (X+Y)
  let Q : ℕ → Prop := fun n => n % 2 = 0 ∧ P n
  letI : DecidablePred Q := Classical.decPred Q
  have hw : (0:ℝ) < W := by exact_mod_cast NeZero.pos W
  have hy : (2:ℝ)*(W:ℝ) ≤ Y := by exact_mod_cast hY
  have hratio : (2:ℝ) ≤ (Y:ℝ)/(W:ℝ) := (le_div_iff₀ hw).2 (by linarith)
  have hbound : ∀ a ∈ A, δ*((Y:ℝ)/(2*(W:ℝ))) ≤
      (((B.filter (fun n => n % W = a.val ∧ Q n)).card:ℕ):ℝ) := by
    intro a ha
    obtain ⟨haeven,hfrac⟩ := hclasses a ha
    let Ba := B.filter (fun n => n % W = a.val)
    have herrorQ := interval_residue_count_error X Y W a.val (NeZero.pos W)
    have herror : |(Ba.card:ℝ) - (Y:ℝ)/(W:ℝ)| < 1 := by
      have hq : |(Ba.card:ℚ) - (Y:ℚ)/(W:ℚ)| < 1 := by
        simpa [Ba, B, Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt a)] using herrorQ
      simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_one] using
        ((Rat.cast_lt (K := ℝ)).2 hq)
    have hBa : (Y:ℝ)/(2*(W:ℝ)) ≤ (Ba.card:ℝ) := by
      have hleft := (abs_lt.mp herror).1
      have heq : (Y:ℝ)/(2*(W:ℝ)) = ((Y:ℝ)/(W:ℝ))/2 := by ring
      rw [heq]
      linarith
    have hBapos : (0:ℝ) < Ba.card := by
      have hypos : (0:ℝ) < Y := by linarith
      have : 0 < (Y:ℝ)/(2*(W:ℝ)) := by positivity
      linarith
    have hm : δ*(Ba.card:ℝ) ≤ ((Ba.filter P).card:ℝ) := (le_div_iff₀ hBapos).mp hfrac
    have hsub : Ba.filter P ⊆ B.filter (fun n => n % W = a.val ∧ Q n) := by
      intro n hn
      obtain ⟨hnBa,hnP⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnB,hnmod⟩ := Finset.mem_filter.mp hnBa
      have hneven : n % 2 = 0 := by
        rw [← Nat.mod_mod_of_dvd n hW, hnmod, haeven]
      exact Finset.mem_filter.mpr ⟨hnB,hnmod,hneven,hnP⟩
    have hc : ((Ba.filter P).card:ℝ) ≤ ((B.filter (fun n => n % W = a.val ∧ Q n)).card:ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact le_trans (mul_le_mul_of_nonneg_left hBa hδ) (le_trans hm hc)
  have hsum := sum_selected_residue_lower_bounds W A B Q (δ*((Y:ℝ)/(2*(W:ℝ)))) hbound
  have ha' : δ*((Y:ℝ)/(2*(W:ℝ)))*((W:ℝ)/4) ≤
      δ*((Y:ℝ)/(2*(W:ℝ)))*(A.card:ℝ) :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have heq : δ*((Y:ℝ)/(2*(W:ℝ)))*((W:ℝ)/4) = δ*(Y:ℝ)/8 := by
    field_simp
    <;> ring
  rw [heq] at ha'
  have hEq : B.filter Q = (Finset.Ioc X (X+Y)).filter (fun n => n % 2 = 0 ∧ P n) := by
    ext n
    simp [B, Q]
  rw [hEq] at hsum
  convert le_trans ha' hsum using 1 <;> congr 1
  apply congrArg Finset.card
  ext n
  simp

#print axioms even_classes_global_count
end GoldbachEvenClasses
