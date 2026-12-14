module
public import CorrelationKernelGrowth
@[expose] public section
namespace PrimeShifts
open MeasureTheory
open scoped SchwartzMap

/-- One integrable majorant works uniformly for every shift pattern. -/
theorem repeatedCoordinateKernel_uniform_integral_bound {m : ℕ}
    (μ : Measure (Fin m → ℝ)) [Measure.HasTemperateGrowth μ]
    (W : 𝓢((Fin m → ℝ), ℂ)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ h : Fin m → ℤ,
      ∫ y, ‖W y * repeatedCoordinateKernel h y‖ ∂μ ≤ A := by
  classical
  let N : ℕ := 2^m
  let C : ℝ := ((m:ℝ)+1)^N * (2:ℝ)^N
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hW : Integrable (fun y => ‖W y‖ + ‖y‖^N * ‖W y‖) μ :=
    (W.integrable (μ := μ)).norm.add (W.integrable_pow_mul μ N)
  have hmajor : Integrable (fun y => C * (‖W y‖ + ‖y‖^N * ‖W y‖)) μ := hW.const_mul C
  refine ⟨∫ y, C * (‖W y‖ + ‖y‖^N * ‖W y‖) ∂μ, ?_, ?_⟩
  · apply integral_nonneg
    intro y
    positivity
  · intro h
    apply integral_mono ((repeatedCoordinateKernel_schwartz_integrable μ W h).norm) hmajor
    intro y
    have hx : 0 ≤ ‖y‖ := norm_nonneg _
    have haux := add_pow_le (show (0:ℝ) ≤ 1 by norm_num) hx N
    simp only [one_pow] at haux
    have hpow : (2:ℝ)^(N-1) ≤ (2:ℝ)^N := pow_le_pow_right₀ (by norm_num) (Nat.sub_le N 1)
    have hcoef : 0 ≤ (1 + ‖y‖^N) := by positivity
    have hsimp : (1+‖y‖)^N ≤ (2:ℝ)^N * (1+‖y‖^N) :=
      haux.trans (mul_le_mul_of_nonneg_right hpow hcoef)
    have hk := repeatedCoordinateKernel_norm_bound h y
    change ‖repeatedCoordinateKernel h y‖ ≤ (((m:ℝ)+1)*(1+‖y‖))^N at hk
    rw [mul_pow] at hk
    have hkernel : ‖repeatedCoordinateKernel h y‖ ≤ C * (1+‖y‖^N) := by
      dsimp [C]
      exact hk.trans (by nlinarith [mul_le_mul_of_nonneg_left hsimp (show (0:ℝ) ≤ ((m:ℝ)+1)^N by positivity)])
    dsimp only
    rw [norm_mul]
    have ht := mul_le_mul_of_nonneg_left hkernel (norm_nonneg (W y))
    nlinarith

#print axioms repeatedCoordinateKernel_uniform_integral_bound
end PrimeShifts
