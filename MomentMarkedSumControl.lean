module
public import MomentMarkedDiagonalSummable
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- A uniform marked envelope with an extra inverse-L factor can be summed
over any family of at most O(L) marked shifts without losing convergence. -/
theorem marked_uniform_errors_sum_tendsto
    (n b : ℕ) (C D C₀ K : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K)
    (J : ℝ → Finset ℤ) (e : ℝ → ℤ → ℝ)
    (hsize : ∀ᶠ L : ℝ in atTop, ((J L).card : ℝ) ≤ K*L)
    (herr : ∀ᶠ L : ℝ in atTop, ∀ a ∈ J L,
      |e L a| ≤ (C₀^n * D) / L^2 +
        (C * ∑ t ∈ Finset.range (n+1), (4*C₀)^t) * ((Real.log L)^b / (L * Real.sqrt L))) :
    Tendsto (fun L : ℝ => ∑ a ∈ J L, e L a) atTop (𝓝 0) := by
  let H : ℝ → ℝ := fun L => (C₀^n * D) / L^2 +
    (C * ∑ t ∈ Finset.range (n+1), (4*C₀)^t) * ((Real.log L)^b / (L * Real.sqrt L))
  have hlim : Tendsto (fun L : ℝ => K * (L * H L)) atTop (𝓝 0) := by
    simpa [H] using tendsto_const_nhds.mul (marked_envelope_times_linear_tendsto n b C D C₀)
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hsize,herr,eventually_ge_atTop (1:ℝ)] with L hJL hbound hL
  have hLpos : 0 < L := by linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hH : 0 ≤ H L := by dsimp [H]; positivity
  have hsum : |∑ a ∈ J L, e L a| ≤ ((J L).card : ℝ) * H L := by
    calc
      _ ≤ ∑ a ∈ J L, |e L a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ J L, H L := Finset.sum_le_sum hbound
      _ = _ := by simp
  have hsize' := mul_le_mul_of_nonneg_right hJL hH
  simpa only [Real.norm_eq_abs] using hsum.trans (by nlinarith [hsize'])

#print axioms marked_uniform_errors_sum_tendsto
end PrimeShifts
