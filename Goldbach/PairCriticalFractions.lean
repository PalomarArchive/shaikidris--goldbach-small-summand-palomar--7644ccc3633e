module
public import Goldbach.PairCutoffProportion
public import GoldbachCriticalFinal
@[expose] public section

/-!
# The represented and unrepresented fractions at a fixed critical cutoff
-/

namespace Goldbach

open Filter Finset

/-- At every fixed positive critical multiplier, both represented and
unrepresented even fractions are eventually bounded below, assuming the
ordinary half-block prime supply needed by the represented fraction. -/
theorem criticalCutoff_twoFractions_of_halfBlockPrimeSupply
    (c a : ℝ) (hc : 0 < c) (ha : 0 < a)
    (halfBlockPrimeSupply : ∀ᶠ X : ℝ in atTop,
      let Y := X ^ (3 / 4 : ℝ)
      a * (Y / Real.log X) ≤ ((PrimeShifts.primesInBlock X (Y / 2)).card : ℝ)) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ ∀ᶠ X : ℝ in atTop,
      let Y := X ^ (3 / 4 : ℝ)
      let h := ⌊c * Real.log X * Real.log (Real.log X)⌋₊
      δ ≤ (((evenBlock X Y).filter (fun N => 0 < smallGoldbachCount h N)).card : ℝ) /
        ((evenBlock X Y).card : ℝ) ∧
      ε ≤ (exceptionalEvenCount X Y h : ℝ) / ((evenBlock X Y).card : ℝ) := by
  obtain ⟨δ, hδ, hrepresented⟩ :=
    criticalCutoff_representedFraction_pos_of_halfBlockPrimeSupply c a hc ha halfBlockPrimeSupply
  obtain ⟨ε, hε, hmissed⟩ := GoldbachEvenClasses.repository_critical_cutoff_positive_miss
    (3 / 4) c (by norm_num) (by norm_num) hc
  refine ⟨δ, ε, hδ, hε, ?_⟩
  filter_upwards [hrepresented, hmissed, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hhit hmiss hX hlogX
  have hy : X ^ (3 / 4 : ℝ) ≤ X := by
    calc
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
      _ = _ := Real.rpow_one X
  have hcutoff : (⌊c * Real.log X * Real.log (Real.log X)⌋₊ : ℝ) ≤
      c * Real.log X * Real.log (Real.log X) :=
    Nat.floor_le (mul_nonneg (mul_nonneg hc.le (by linarith)) (Real.log_nonneg hlogX))
  exact ⟨hhit, hmiss _ le_rfl hy _ hcutoff⟩

end Goldbach
