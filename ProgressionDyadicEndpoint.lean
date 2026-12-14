module
public import ProgressionPowerMargin
@[expose] public section
namespace PrimeShifts
open Filter
open scoped Topology

/-- The accumulated prime-power cost is smaller than the interval length
by any fixed power of L when σ+1/2<θ. The hypotheses allow rounded cutoffs
and endpoints and hold uniformly for any functions satisfying the bounds. -/
theorem prime_power_cost_dyadic_endpoint_tendsto_zero
    (σ θ : ℝ) (hmargin : σ + 1/2 < θ) (k : ℕ)
    (N T Y : ℝ → ℝ)
    (hdata : ∀ᶠ L : ℝ in atTop,
      0 ≤ N L ∧ N L ≤ Real.exp (σ*L) ∧
      1 ≤ T L ∧ T L ≤ 2*Real.exp L ∧ Real.exp (θ*L) ≤ Y L) :
    Tendsto (fun L : ℝ =>
      ((N L * (2 * Real.sqrt (T L) * Real.log (T L))) / Y L) * L^k) atTop (𝓝 0) := by
  let δ : ℝ := θ - σ - 1/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlimit : Tendsto (fun L : ℝ => 8 * (L^(k+1) * Real.exp (-δ*L))) atTop (𝓝 0) := by
    simpa using (prime_power_margin_absorbs_logs δ hδ k).const_mul 8
  apply squeeze_zero' ?_ ?_ hlimit
  · filter_upwards [hdata, eventually_ge_atTop (1:ℝ)] with L hd hL
    obtain ⟨hN,_,hT,_,hY⟩ := hd
    have hYpos : 0 < Y L := (Real.exp_pos _).trans_le hY
    exact mul_nonneg (div_nonneg (mul_nonneg hN (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.log_nonneg hT))) hYpos.le) (pow_nonneg (by linarith) _)
  · filter_upwards [hdata, eventually_ge_atTop (1:ℝ)] with L hd hL
    obtain ⟨hN,hNup,hT,hTup,hY⟩ := hd
    have hYpos : 0 < Y L := (Real.exp_pos _).trans_le hY
    have hsqrt : Real.sqrt (T L) ≤ 2 * Real.exp (L/2) := by
      calc
        _ ≤ Real.sqrt (4 * Real.exp L) := Real.sqrt_le_sqrt (by nlinarith [Real.exp_pos L])
        _ = _ := by rw [Real.sqrt_mul (by norm_num), ← Real.exp_half]; norm_num
    have hlog : Real.log (T L) ≤ 2*L := by
      have hh := Real.log_le_log (by linarith : 0 < T L) hTup
      rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (ne_of_gt (Real.exp_pos L)), Real.log_exp] at hh
      have hlog2 : Real.log 2 ≤ 1 := by
        have hh := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
        linarith
      linarith
    have hlog0 : 0 ≤ Real.log (T L) := Real.log_nonneg hT
    have hnum : N L * (2 * Real.sqrt (T L) * Real.log (T L)) ≤
        Real.exp (σ*L) * (2 * (2 * Real.exp (L/2)) * (2*L)) := by
      gcongr
    have hdiv : (N L * (2 * Real.sqrt (T L) * Real.log (T L))) / Y L ≤
        (Real.exp (σ*L) * (2 * (2 * Real.exp (L/2)) * (2*L))) / Real.exp (θ*L) := by
      apply div_le_div₀ ?_ hnum (Real.exp_pos _) hY
      positivity
    have hmult := mul_le_mul_of_nonneg_right hdiv (pow_nonneg (by linarith : 0 ≤ L) k)
    refine hmult.trans_eq ?_
    have hexp : Real.exp (σ*L) * Real.exp (L/2) / Real.exp (θ*L) = Real.exp (-δ*L) := by
      rw [← Real.exp_add, ← Real.exp_sub]
      congr 1
      dsimp [δ]
      ring
    calc
      _ = (8 * L^(k+1)) * (Real.exp (σ*L) * Real.exp (L/2) / Real.exp (θ*L)) := by ring
      _ = _ := by rw [hexp]; ring

/-- Specialization to X=exp L and the manuscript block length
Y=exp(θL), for any rounded modulus cutoff satisfying its exponential bound. -/
theorem prime_power_cost_manuscript_block_tendsto_zero
    (σ θ : ℝ) (hθ : θ ≤ 1) (hmargin : σ + 1/2 < θ) (k : ℕ)
    (N : ℝ → ℕ) (hN : ∀ᶠ L : ℝ in atTop, (N L:ℝ) ≤ Real.exp (σ*L)) :
    Tendsto (fun L : ℝ =>
      (((N L:ℝ) * (2 * Real.sqrt (Real.exp L + Real.exp (θ*L)) *
        Real.log (Real.exp L + Real.exp (θ*L)))) / Real.exp (θ*L)) * L^k) atTop (𝓝 0) := by
  apply prime_power_cost_dyadic_endpoint_tendsto_zero σ θ hmargin k
    (fun L => (N L:ℝ)) (fun L => Real.exp L + Real.exp (θ*L)) (fun L => Real.exp (θ*L))
  filter_upwards [hN, eventually_ge_atTop (1:ℝ)] with L hN Lpos
  have hθL : θ*L ≤ L := by nlinarith
  have he : Real.exp (θ*L) ≤ Real.exp L := Real.exp_le_exp.mpr hθL
  have heone : (1:ℝ) ≤ Real.exp L := by
    simpa using Real.exp_le_exp.mpr (show (0:ℝ) ≤ L by linarith)
  refine ⟨by positivity, hN, ?_, ?_, le_rfl⟩
  · have := Real.exp_pos (θ*L); linarith
  · linarith

#print axioms prime_power_cost_manuscript_block_tendsto_zero
#print axioms prime_power_cost_dyadic_endpoint_tendsto_zero
end PrimeShifts
