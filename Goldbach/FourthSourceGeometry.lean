module
public import Goldbach.ManuscriptPaddingRadius
public import Goldbach.IntegerConditionedRestriction
public import SmallRadiusFullSource
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter PrimeShifts
open scoped Topology

/-- All integer sources in the rounded block remain positive after shifts
with absolute value bounded by the manuscript's fourth-power radius. -/
theorem rounded_integer_block_fourth_radius_positive
    (θ : ℝ) (J : ℝ → Finset ℤ) (D : ℝ → ℤ)
    (hD : ∀ᶠ L : ℝ in atTop, (D L:ℝ) ≤ L^4 ∧ ∀ a ∈ J L, |a| ≤ D L) :
    ∀ᶠ L : ℝ in atTop,
      ∀ n ∈ Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L),
        ∀ a ∈ J L, 0 < (n:ℤ)+a := by
  filter_upwards [hD,(Real.tendsto_exp_div_pow_atTop 4).eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℝ)] with L hDL hexp hL
  have hLpos : 0 < L := by linarith
  have hLpow : L^4 ≤ Real.exp L := (one_le_div (pow_pos hLpos 4)).mp hexp
  have hceil : Real.exp L ≤ (⌈Real.exp L⌉₊:ℝ) := Nat.le_ceil _
  intro n hn a ha
  have hnint : (⌈Real.exp L⌉₊:ℤ) < n := by
    exact_mod_cast (Finset.mem_Ioc.mp hn).1
  have hDreal : (D L:ℝ) ≤ (⌈Real.exp L⌉₊:ℝ) := hDL.1.trans (hLpow.trans hceil)
  have hDint : D L ≤ (⌈Real.exp L⌉₊:ℤ) := by exact_mod_cast hDreal
  have ha' := (abs_le.mp (hDL.2 a ha)).1
  omega

#print axioms rounded_integer_block_fourth_radius_positive
end GoldbachEvenClasses
