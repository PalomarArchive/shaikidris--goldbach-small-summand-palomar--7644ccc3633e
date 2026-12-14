module
public import GoldbachLimitFullMargin
@[expose] public section
namespace GoldbachLimit
open Goldbach

/-- Every exponent strictly above 37/100 admits a truncation height in the
paper's limiting interval, with all displayed elementary strict constraints. -/
theorem limiting_height_exists (η : ℝ) (hη : (37:ℝ)/100 < η) :
    ∃ u : ℝ, (62:ℝ)/100 < u ∧ u < 63/100 ∧ 1-η < u ∧
      u < 3/4 ∧ u+u/2 < 1 ∧ u+1/4+1/25 < 1 := by
  let a : ℝ := max (62/100) (1-η)
  have ha : a < 63/100 := by dsimp [a]; exact max_lt (by norm_num) (by linarith)
  refine ⟨(a+63/100)/2,?_,?_,?_,?_,?_,?_⟩
  · have h := le_max_left (62/100:ℝ) (1-η); dsimp [a] at *; linarith
  · linarith
  · have h := le_max_right (62/100:ℝ) (1-η); dsimp [a] at *; linarith
  · linarith
  · linarith
  · linarith

/-- The strict arithmetic margin is available for every headline exponent
above 37/100, with one height shared across the complete rectangle. -/
theorem limiting_margin_for_headline_exponent (η : ℝ) (hη : (37:ℝ)/100 < η) :
    ∃ u : ℝ, 1-η < u ∧ u < 63/100 ∧ u+u/2 < 1 ∧ u+1/4+1/25 < 1 ∧
      ∀ s ν : ℝ, (1:ℝ)/2 ≤ s → s < 1 → (1:ℝ)/50 ≤ ν → ν ≤ 63/200 →
        0 < zeroDensityMargin (3/4) u s ν := by
  obtain ⟨u,hu0,hu1,huη,_,huv,hshort⟩ := limiting_height_exists η hη
  exact ⟨u,huη,hu1,huv,hshort,fun s ν hs0 hs1 hν0 hν1 =>
    limiting_cutoff_full_strict_margin s ν u hs0 hs1 hν0 hν1 hu0 hu1⟩

#print axioms limiting_height_exists
#print axioms limiting_margin_for_headline_exponent
end GoldbachLimit
