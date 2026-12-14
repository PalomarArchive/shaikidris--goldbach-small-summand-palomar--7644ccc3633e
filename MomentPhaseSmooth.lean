module
public import MomentCoordinateSmooth
@[expose] public section
namespace PrimeShifts
open MeasureTheory FourierTransform Finset
open scoped SchwartzMap FourierTransform ContDiff

/-- The unit-frequency phase integral of a Schwartz weight is smooth in all
physical coordinates. -/
theorem fourierPhaseEval_smooth {m : ℕ} (W : 𝓢((Fin m → ℝ), ℂ)) :
    ContDiff ℝ ∞ (fourierPhaseEval W) := by
  let u := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)
  let g : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ u W
  let c : ℝ := (2 * Real.pi)⁻¹
  have hc : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have heq : fourierPhaseEval W = fun x => (𝓕 g) (c • (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m))) := by
    funext x
    unfold fourierPhaseEval
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    have hmp := PiLp.volume_preserving_toLp (Fin m)
    rw [← hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurableEmbedding]
    apply integral_congr_ae
    filter_upwards with y
    simp only [g, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, smul_eq_mul]
    unfold coordinateModulation
    congr 2
    rw [inner_smul_right]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    dsimp [c]
    push_cast
    field_simp [hc]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [heq]
  have hg : ContDiff ℝ ∞ (𝓕 g : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) := (𝓕 g).smooth'
  have hx : ContDiff ℝ ∞ (fun x : Fin m → ℝ => c • (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m))) := by
    exact PiLp.contDiff_toLp.const_smul c
  exact hg.comp hx

#print axioms fourierPhaseEval_smooth
end PrimeShifts
