module
public import GoldbachLimitCentral
@[expose] public section
namespace GoldbachLimit
open Goldbach

/-- Full strict polynomial-count margin on the limiting paper rectangle for
all heights in the stated open interval below 63/100. -/
theorem limiting_cutoff_full_strict_margin (s ν u : ℝ)
    (hs0 : (1:ℝ)/2 ≤ s) (hs1 : s < 1)
    (hν0 : (1:ℝ)/50 ≤ ν) (hν1 : ν ≤ 63/200)
    (hu0 : (62:ℝ)/100 < u) (hu1 : u < 63/100) :
    0 < zeroDensityMargin (3/4) u s ν := by
  by_cases hhigh : (97:ℝ)/100 ≤ s
  · exact limiting_high_strip_margin_below s ν u hhigh hs1 hν0 hν1 hu1.le
  · have hscompact : s ≤ (97:ℝ)/100 := by linarith
    by_cases hout : s ≤ 69/100 ∨ 71/100 ≤ s ∨ ν ≤ 17/100 ∨ 18/100 ≤ ν
    · exact limiting_exterior_compact_margin_below s ν u hs0 hscompact hν0 hν1 hout hu1.le
    · have hsl : (69:ℝ)/100 ≤ s := by by_contra hh; exact hout (Or.inl (by linarith))
      have hsh : s ≤ (71:ℝ)/100 := by by_contra hh; exact hout (Or.inr (Or.inl (by linarith)))
      have hvl : (17:ℝ)/100 ≤ ν := by by_contra hh; exact hout (Or.inr (Or.inr (Or.inl (by linarith))))
      have hvh : ν ≤ (18:ℝ)/100 := by by_contra hh; exact hout (Or.inr (Or.inr (Or.inr (by linarith))))
      exact limiting_central_box_margin s ν u hsl hsh hvl hvh hu0 hu1

#print axioms limiting_cutoff_full_strict_margin
end GoldbachLimit
