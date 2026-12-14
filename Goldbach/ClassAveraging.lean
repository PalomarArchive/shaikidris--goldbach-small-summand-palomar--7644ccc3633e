module
public import Mathlib
@[expose] public section
namespace GoldbachEvenClasses
open Finset

/-- Disjoint residue fibers add their individual lower bounds to a global
count. This includes arbitrary predicates and handles an empty class set. -/
theorem sum_selected_residue_lower_bounds (W : ℕ) [NeZero W] (A : Finset (ZMod W))
    (B : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (η : ℝ)
    (hlower : ∀ a ∈ A, η ≤ (((B.filter (fun n => n % W = a.val ∧ P n)).card:ℕ):ℝ)) :
    η*(A.card:ℝ) ≤ (((B.filter (fun n => P n)).card:ℕ):ℝ) := by
  classical
  let F : ZMod W → Finset ℕ := fun a => B.filter (fun n => n % W = a.val ∧ P n)
  have hdisj : (A : Set (ZMod W)).PairwiseDisjoint F := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro n hna hnb
    have hna' := (Finset.mem_filter.mp hna).2.1
    have hnb' := (Finset.mem_filter.mp hnb).2.1
    apply hab
    apply ZMod.val_injective
    exact hna'.symm.trans hnb'
  have hsub : A.biUnion F ⊆ B.filter P := by
    intro n hn
    obtain ⟨a,ha,hna⟩ := Finset.mem_biUnion.mp hn
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hna).1,(Finset.mem_filter.mp hna).2.2⟩
  have hsum : η*(A.card:ℝ) ≤ ∑ a ∈ A, ((F a).card:ℝ) := by
    calc
      η*(A.card:ℝ) = ∑ _a ∈ A, η := by simp [mul_comm]
      _ ≤ ∑ a ∈ A, ((F a).card:ℝ) := by
        apply Finset.sum_le_sum
        intro a ha
        exact hlower a ha
  have hcard : ∑ a ∈ A, ((F a).card:ℝ) = ((A.biUnion F).card:ℝ) := by
    exact_mod_cast (Finset.card_biUnion hdisj).symm
  rw [hcard] at hsum
  exact hsum.trans (by exact_mod_cast Finset.card_le_card hsub)

#print axioms sum_selected_residue_lower_bounds
end GoldbachEvenClasses
