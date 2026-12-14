module
public import Mathlib
@[expose] public section
namespace GoldbachEvenClasses
open Finset

/-- Greedy variable-length blocks lose at most one maximum block length.
Every local bound is charged once, because the intervals are disjoint. -/
theorem bounded_variable_block_lower_bound (D : ℕ) (d : ℕ → ℕ) (P : ℕ → Prop)
    [DecidablePred P] (ε : ℝ) (hε : 0 ≤ ε) :
    ∀ (Y X : ℕ),
      (∀ a, X ≤ a → a ≤ X+Y → 0 < d a ∧ d a ≤ D ∧
        ε*(d a:ℝ) ≤ (((Finset.Ioc a (a+d a)).filter P).card:ℝ)) →
      ε*((Y:ℝ)-(D:ℝ)) ≤ (((Finset.Ioc X (X+Y)).filter P).card:ℝ) := by
  classical
  intro Y
  induction Y using Nat.strong_induction_on with
  | h Y ih =>
    intro X hlocal
    by_cases hsmall : Y ≤ D
    · have hh : (Y:ℝ) ≤ D := by exact_mod_cast hsmall
      have hn : ε*((Y:ℝ)-(D:ℝ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε (by linarith)
      exact le_trans hn (by positivity)
    · have hDY : D < Y := Nat.lt_of_not_ge hsmall
      obtain ⟨hdpos,hdD,hfirst⟩ := hlocal X le_rfl (by omega)
      have hdY : d X ≤ Y := le_trans hdD (le_of_lt hDY)
      have hlt : Y-d X < Y := Nat.sub_lt (by omega) hdpos
      have htail := ih (Y-d X) hlt (X+d X) (by
        intro a ha haend
        exact hlocal a (by omega) (by omega))
      have hsplit : (Finset.Ioc X (X+Y)).filter P =
          ((Finset.Ioc X (X+d X)).filter P) ∪
          ((Finset.Ioc (X+d X) (X+Y)).filter P) := by
        rw [← Finset.filter_union, Finset.Ioc_union_Ioc_eq_Ioc (by omega) (by omega)]
      have hdisj : Disjoint ((Finset.Ioc X (X+d X)).filter P)
          ((Finset.Ioc (X+d X) (X+Y)).filter P) := by
        exact (Finset.Ioc_disjoint_Ioc_of_le (le_refl (X+d X))).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hc : (((Finset.Ioc X (X+Y)).filter P).card:ℝ) =
          (((Finset.Ioc X (X+d X)).filter P).card:ℝ) +
          (((Finset.Ioc (X+d X) (X+Y)).filter P).card:ℝ) := by
        rw [hsplit, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
      have htail' : ε*(((Y-d X:ℕ):ℝ)-(D:ℝ)) ≤
          (((Finset.Ioc (X+d X) (X+Y)).filter P).card:ℝ) := by
        simpa [Nat.add_sub_of_le hdY, Nat.add_assoc] using htail
      have hcast : ((Y-d X:ℕ):ℝ) = (Y:ℝ)-(d X:ℝ) := by exact Nat.cast_sub hdY
      rw [hcast] at htail'
      rw [hc]
      nlinarith

#print axioms bounded_variable_block_lower_bound
end GoldbachEvenClasses
