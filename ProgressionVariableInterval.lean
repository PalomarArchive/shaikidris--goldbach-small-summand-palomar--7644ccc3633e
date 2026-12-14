module
public import ProgressionDyadicEndpoint
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- For varying source intervals, the same von Mangoldt saving transfers
to primes if the cutoff, endpoint and length satisfy the displayed bounds.
This covers rounded and half-block intervals once their geometry is supplied. -/
theorem prime_progression_saving_variable_interval
    (σ θ : ℝ) (hmargin : σ + 1/2 < θ) (k : ℕ)
    (N : ℝ → ℕ) (X Y : ℝ → ℝ)
    (hdata : ∀ᶠ L : ℝ in atTop,
      (N L:ℝ) ≤ Real.exp (σ*L) ∧ 1 ≤ X L + Y L ∧
        X L + Y L ≤ 2*Real.exp L ∧ Real.exp (θ*L) ≤ Y L)
    (hMangoldt : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (N L),
        maxMangoldtBlockError (X L) (Y L) q) / Y L) * L^k) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (N L),
        maxReducedProgressionError (primesInBlock (X L) (Y L)) (Y L) q) / Y L) * L^k)
      atTop (𝓝 0) := by
  have hgeometry : ∀ᶠ L : ℝ in atTop,
      0 ≤ (N L:ℝ) ∧ (N L:ℝ) ≤ Real.exp (σ*L) ∧
      1 ≤ X L + Y L ∧ X L + Y L ≤ 2*Real.exp L ∧ Real.exp (θ*L) ≤ Y L := by
    filter_upwards [hdata] with L hL
    exact ⟨by positivity,hL⟩
  have hpowers := prime_power_cost_dyadic_endpoint_tendsto_zero σ θ hmargin k
    (fun L => (N L:ℝ)) (fun L => X L+Y L) Y hgeometry
  have hupper := hMangoldt.add hpowers
  simp only [zero_add] at hupper
  apply squeeze_zero' ?_ ?_ hupper
  · filter_upwards [hdata,eventually_ge_atTop (1:ℝ)] with L hd hL
    have hY : 0 < Y L := (Real.exp_pos _).trans_le hd.2.2.2
    apply mul_nonneg
    · apply div_nonneg ?_ hY.le
      exact Finset.sum_nonneg (fun q hq => maxReducedProgressionError_nonneg _ _ _)
    · exact pow_nonneg (by linarith) _
  · filter_upwards [hdata,eventually_ge_atTop (1:ℝ)] with L hd hL
    have hY : 0 < Y L := (Real.exp_pos _).trans_le hd.2.2.2
    have hh := squarefree_prime_error_sum_le_mangoldt_cutoff (X L) (Y L) (N L) hd.2.1
    have hh' := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hh hY.le) (pow_nonneg (by linarith : 0 ≤ L) k)
    simpa only [add_div, add_mul] using hh'

#print axioms prime_progression_saving_variable_interval
end PrimeShifts
