module
public import CorrelationKernelUniform
@[expose] public section
namespace PrimeShifts
open MeasureTheory Filter
open scoped SchwartzMap

/-- The repeated-coordinate kernel has an arbitrary-power tail, uniformly
in the shift pattern. -/
theorem repeatedCoordinateKernel_box_tail {m : ℕ}
    (μ : Measure (Fin m → ℝ)) [Measure.HasTemperateGrowth μ]
    (W : 𝓢((Fin m → ℝ), ℂ)) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : Fin m → ℤ) (R : ℝ), 0 < R →
      ‖∫ y, (if ∃ i, R < |y i| then W y * repeatedCoordinateKernel h y else 0) ∂μ‖ ≤
      (C / R^M) * (∫ y, ‖y‖^M * ‖W y‖ + ‖y‖^(M+2^m) * ‖W y‖ ∂μ) := by
  classical
  let N : ℕ := 2^m
  let C : ℝ := ((m:ℝ)+1)^N * (2:ℝ)^N
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro h R hR
  have hden : 0 < R^M := pow_pos hR _
  have hweight : Integrable (fun y => (C/R^M) *
      (‖y‖^M * ‖W y‖ + ‖y‖^(M+N) * ‖W y‖)) μ :=
    ((W.integrable_pow_mul μ M).add (W.integrable_pow_mul μ (M+N))).const_mul _
  have hpoint (y : Fin m → ℝ) :
      ‖(if ∃ i, R < |y i| then W y * repeatedCoordinateKernel h y else 0)‖ ≤
        (C/R^M) * (‖y‖^M * ‖W y‖ + ‖y‖^(M+N) * ‖W y‖) := by
    by_cases hy : ∃ i, R < |y i|
    · rw [if_pos hy]
      obtain ⟨i,hi⟩ := hy
      have hynorm : R ≤ ‖y‖ := le_trans (le_of_lt hi) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i)
      have hpow : R^M ≤ ‖y‖^M := pow_le_pow_left₀ hR.le hynorm M
      have hx : 0 ≤ ‖y‖ := norm_nonneg _
      have haux := add_pow_le (show (0:ℝ) ≤ 1 by norm_num) hx N
      simp only [one_pow] at haux
      have hpow2 : (2:ℝ)^(N-1) ≤ (2:ℝ)^N := pow_le_pow_right₀ (by norm_num) (Nat.sub_le N 1)
      have hsimp : (1+‖y‖)^N ≤ (2:ℝ)^N * (1+‖y‖^N) :=
        haux.trans (mul_le_mul_of_nonneg_right hpow2 (by positivity))
      have hk := repeatedCoordinateKernel_norm_bound h y
      change ‖repeatedCoordinateKernel h y‖ ≤ (((m:ℝ)+1)*(1+‖y‖))^N at hk
      rw [mul_pow] at hk
      have hkernel : ‖repeatedCoordinateKernel h y‖ ≤ C * (1+‖y‖^N) := by
        dsimp [C]
        exact hk.trans (by nlinarith [mul_le_mul_of_nonneg_left hsimp (show (0:ℝ) ≤ ((m:ℝ)+1)^N by positivity)])
      rw [norm_mul]
      have hbase := mul_le_mul_of_nonneg_left hkernel (norm_nonneg (W y))
      have hmult := mul_le_mul_of_nonneg_left hpow
        (show 0 ≤ C*(1+‖y‖^N)*‖W y‖ by positivity)
      rw [pow_add]
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hden).2
      nlinarith
    · simp only [hy, ↓reduceIte, norm_zero]
      positivity
  calc
    _ ≤ ∫ y, (C/R^M) * (‖y‖^M * ‖W y‖ + ‖y‖^(M+N) * ‖W y‖) ∂μ :=
      norm_integral_le_of_norm_le hweight (Filter.Eventually.of_forall hpoint)
    _ = _ := by rw [integral_const_mul]

#print axioms repeatedCoordinateKernel_box_tail
end PrimeShifts
