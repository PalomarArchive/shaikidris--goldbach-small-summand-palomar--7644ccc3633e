module
public import Goldbach.Theorem1Assembly
@[expose] public section

/-!
# Prime-count calibration at the logarithmic cutoff

The base-point logarithm is denoted by `L`; the block scale is obtained by
composing these limits with `Real.tendsto_log_atTop`.
-/

namespace Goldbach

open Filter Finset
open scoped Topology

private theorem tendsto_criticalCutoffHeight (c : ℝ) (hc : 0 < c) :
    Tendsto (fun L : ℝ => c * L * Real.log L) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_id
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 / c)] with L hL hlogL
  have hclog : 1 ≤ c * Real.log L := by
    simpa [hc.ne'] using mul_le_mul_of_nonneg_left hlogL hc.le
  calc
    L = L * 1 := by ring
    _ ≤ L * (c * Real.log L) := mul_le_mul_of_nonneg_left hclog (by linarith)
    _ = _ := by ring

private theorem tendsto_log_div_self : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)

/-- At the floored critical cutoff, the small-prime count divided by the
base-point logarithm tends to the cutoff multiplier. -/
theorem tendsto_oddPrimeCount_criticalCutoff (c : ℝ) (hc : 0 < c) :
    Tendsto (fun L : ℝ => ((oddPrimesUpTo ⌊c * L * Real.log L⌋₊).card : ℝ) / L)
      atTop (𝓝 c) := by
  let height := fun L : ℝ => c * L * Real.log L
  let cutoff := fun L : ℝ => ⌊height L⌋₊
  have hheight := tendsto_criticalCutoffHeight c hc
  have hcutoff : Tendsto cutoff atTop atTop := tendsto_nat_floor_atTop.comp hheight
  have hfloorRatio : Tendsto (fun L => (cutoff L : ℝ) / height L) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp hheight
  have hpnt := tendsto_oddPrimesUpTo_card_div_pnt.comp hcutoff
  have hlogFloor :
      Tendsto (fun L => Real.log ((cutoff L : ℝ) / height L) / Real.log L) atTop (𝓝 0) :=
    (hfloorRatio.log one_ne_zero).div_atTop Real.tendsto_log_atTop
  have hlogC : Tendsto (fun L => Real.log c / Real.log L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hlogLog := tendsto_log_div_self.comp Real.tendsto_log_atTop
  have hlogCutoff : Tendsto (fun L : ℝ => Real.log (cutoff L : ℝ) / Real.log L) atTop (𝓝 1) := by
    have hadd := ((hlogFloor.add hlogC).add (tendsto_const_nhds (x := (1 : ℝ)))).add hlogLog
    simp only [zero_add, add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ), hcutoff.eventually_ge_atTop 2]
      with L hL hn
    have hLpos : 0 < L := by linarith
    have hlogL : 0 < Real.log L := Real.log_pos hL
    have hnpos : 0 < (cutoff L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hUpos : 0 < height L := mul_pos (mul_pos hc hLpos) hlogL
    have hlogU : Real.log (height L) = Real.log c + Real.log L + Real.log (Real.log L) := by
      dsimp only [height]
      rw [Real.log_mul (mul_ne_zero hc.ne' hLpos.ne') hlogL.ne', Real.log_mul hc.ne' hLpos.ne']
    change Real.log ((cutoff L : ℝ) / height L) / Real.log L + Real.log c / Real.log L +
      1 + Real.log (Real.log L) / Real.log L = Real.log (cutoff L : ℝ) / Real.log L
    rw [Real.log_div hnpos.ne' hUpos.ne', hlogU]
    field_simp [hlogL.ne']
    ring
  have hcalibration := hpnt.mul
    (hfloorRatio.mul (tendsto_const_nhds (x := c) |>.div hlogCutoff one_ne_zero))
  simp only [one_mul, div_one] at hcalibration
  refine hcalibration.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), hcutoff.eventually_ge_atTop 2] with L hL hn
  have hLpos : 0 < L := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos hL
  have hnpos : 0 < (cutoff L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn : 0 < Real.log (cutoff L : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < cutoff L by omega))
  change (((oddPrimesUpTo (cutoff L)).card : ℝ) / ((cutoff L : ℝ) / Real.log (cutoff L : ℝ))) *
    (((cutoff L : ℝ) / height L) * (c / (Real.log (cutoff L : ℝ) / Real.log L))) =
    ((oddPrimesUpTo (cutoff L)).card : ℝ) / L
  dsimp only [height]
  field_simp [hc.ne', hLpos.ne', hlogL.ne', hnpos.ne', hlogn.ne']

/-- Every fixed positive critical multiplier eventually gives an admissible
cutoff for the normalized pair moment. -/
theorem eventually_criticalCutoff_in_pair_range (c H : ℝ) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop,
      H ≤ (⌊c * L * Real.log L⌋₊ : ℝ) ∧ (⌊c * L * Real.log L⌋₊ : ℝ) ≤ L^2 := by
  have hlarge : Tendsto (fun L : ℝ => (⌊c * L * Real.log L⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_nat_floor_atTop.comp (tendsto_criticalCutoffHeight c hc))
  have hsmall := tendsto_log_div_self.eventually (Iio_mem_nhds (show 0 < 1/c by positivity))
  filter_upwards [hlarge.eventually_ge_atTop H, hsmall, eventually_gt_atTop (1 : ℝ)]
    with L hlow hupper hL
  have hLpos : 0 < L := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos hL
  have hsmall' : c * Real.log L ≤ L := by
    have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hLpos).mp hupper.le) hc.le
    have hcancel : c * (1 / c * L) = L := by field_simp
    rwa [hcancel] at hh
  refine ⟨hlow, ?_⟩
  calc
    _ ≤ c * L * Real.log L := Nat.floor_le (by positivity)
    _ = L * (c * Real.log L) := by ring
    _ ≤ L * L := mul_le_mul_of_nonneg_left hsmall' hLpos.le
    _ = L^2 := by ring

/-- Calibrate the subcritical prime count without a lower bound on the cutoff.
This includes bounded and non-monotone cutoff functions. -/
theorem tendsto_oddPrimeCount_subcriticalCutoff (h : ℝ → ℕ)
    (subcritical : Tendsto (fun X : ℝ => (h X : ℝ) / (Real.log X * Real.log (Real.log X)))
      atTop (𝓝 0)) :
    Tendsto (fun X : ℝ => ((oddPrimesUpTo (h X)).card : ℝ) / Real.log X) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let c := ε / 2
  have hc : 0 < c := by dsimp only [c]; positivity
  have hcε : c < ε := by dsimp only [c]; linarith
  have hnear := (tendsto_oddPrimeCount_criticalCutoff c hc).eventually (Iio_mem_nhds hcε)
  have hto := (Real.tendsto_log_atTop.eventually hnear)
  have hbelow := subcritical.eventually (Iio_mem_nhds hc)
  filter_upwards [hto, hbelow, Real.tendsto_log_atTop.eventually_gt_atTop 1] with X hcount hr hL
  have hlogpos : 0 < Real.log X := by linarith
  have hdenom : 0 < Real.log X * Real.log (Real.log X) := mul_pos hlogpos (Real.log_pos hL)
  have hh : h X ≤ ⌊c * Real.log X * Real.log (Real.log X)⌋₊ := by
    apply Nat.le_floor
    have hmul := (div_lt_iff₀ hdenom).mp hr
    nlinarith
  have hcounts : (oddPrimesUpTo (h X)).card ≤
      (oddPrimesUpTo ⌊c * Real.log X * Real.log (Real.log X)⌋₊).card := by
    exact card_le_card (filter_subset_filter _ (Icc_subset_Icc_right hh))
  have hscale := div_le_div_of_nonneg_right (Nat.cast_le.mpr hcounts) hlogpos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hscale.trans_lt hcount

end Goldbach
