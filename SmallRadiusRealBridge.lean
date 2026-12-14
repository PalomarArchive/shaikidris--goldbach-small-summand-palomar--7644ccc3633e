module
public import SmallRadiusSignedDivergent
public import PrimeShifts.BlockParameters
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

theorem direct_floor_ratio_tendsto (d : ℝ → ℝ)
    (hd : Tendsto (fun L : ℝ => d L / L) atTop atTop) :
    Tendsto (fun L : ℝ => (⌊d L⌋₊ : ℝ) / L) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  filter_upwards [hd.eventually (eventually_ge_atTop (max (2*B) 2)),
    eventually_ge_atTop (1 : ℝ)] with L hratio hL
  have hLpos : 0 < L := by linarith
  have hratio2 : 2 ≤ d L / L := (le_max_right _ _).trans hratio
  have hd2 : 2 ≤ d L := by
    have hh := (le_div_iff₀ hLpos).mp hratio2
    nlinarith
  have hhalf := floor_radius_ratio_half_le (d L) L hd2 hLpos
  have hB : B ≤ d L / (2 * L) := by
    have hb := (le_max_left (2*B) (2 : ℝ)).trans hratio
    have heq : d L / (2 * L) = (d L / L) / 2 := by ring
    rw [heq]
    linarith
  exact hB.trans hhalf

theorem real_floor_budget_transfer (d : ℝ → ℝ) (H : ℝ → Finset ℤ) (C : ℝ)
    (hC : 0 ≤ C)
    (hd : Tendsto (fun L : ℝ => d L / L) atTop atTop)
    (hb : ∀ᶠ L : ℝ in atTop,
      (H L).card ≤ C*L / Real.log (Real.log (d L/L))) :
    ∀ᶠ L : ℝ in atTop,
      (H L).card ≤ C*L / Real.log (Real.log ((⌊d L⌋₊ : ℝ)/L)) := by
  have hf := direct_floor_ratio_tendsto d hd
  have hlog := Real.tendsto_log_atTop.comp hf
  have hloglog := Real.tendsto_log_atTop.comp hlog
  filter_upwards [hb, hf.eventually_ge_atTop 2, hlog.eventually_ge_atTop 1,
    hloglog.eventually_ge_atTop 1, hd.eventually_ge_atTop 2,
    eventually_ge_atTop (1 : ℝ)] with L hb hfloor hlog hloglog hratio hL
  simp only [Function.comp_apply] at hlog hloglog
  have hLpos : 0 < L := by linarith
  have hdpos : 0 ≤ d L := by
    have hh := (le_div_iff₀ hLpos).mp hratio
    nlinarith
  have hle : (⌊d L⌋₊ : ℝ)/L ≤ d L/L :=
    div_le_div_of_nonneg_right (Nat.floor_le hdpos) hLpos.le
  have hinner := Real.log_le_log (show 0 < (⌊d L⌋₊ : ℝ)/L by linarith) hle
  have houter := Real.log_le_log (show 0 < Real.log ((⌊d L⌋₊ : ℝ)/L) by linarith) hinner
  have hcomp := div_le_div_of_nonneg_left (show 0 ≤ C*L by positivity)
    (show 0 < Real.log (Real.log ((⌊d L⌋₊ : ℝ)/L)) by linarith) houter
  exact hb.trans hcomp

#print axioms direct_floor_ratio_tendsto
#print axioms real_floor_budget_transfer
end PrimeShifts
