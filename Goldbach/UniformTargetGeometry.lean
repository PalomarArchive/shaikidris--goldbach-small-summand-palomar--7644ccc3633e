module
public import Goldbach.PaddedEligibility
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter PrimeShifts
open scoped Topology

/-- The manuscript radius is small enough that every integer in the source
block stays positive under every shift in that radius, uniformly in the shift. -/
theorem fourth_floor_uniform_target_positive (θ : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      ∀ n ∈ Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L),
        ∀ a : ℤ, |a| ≤ (⌊L^4⌋₊:ℤ) → 0 < (n:ℤ)+a := by
  filter_upwards [fourth_floor_radius_admissible] with L hL
  intro n hn a ha
  have hnint : (⌈Real.exp L⌉₊:ℤ) < n := by
    exact_mod_cast (Finset.mem_Ioc.mp hn).1
  have hceil : Real.exp L ≤ (⌈Real.exp L⌉₊:ℝ) := Nat.le_ceil _
  have hDreal : ((⌊L^4⌋₊:ℤ):ℝ) ≤ (⌈Real.exp L⌉₊:ℝ) := hL.2.2.1.trans hceil
  have hDint : (⌊L^4⌋₊:ℤ) ≤ (⌈Real.exp L⌉₊:ℤ) := by exact_mod_cast hDreal
  have ha' := (abs_le.mp ha).1
  omega

#print axioms fourth_floor_uniform_target_positive
end GoldbachEvenClasses
