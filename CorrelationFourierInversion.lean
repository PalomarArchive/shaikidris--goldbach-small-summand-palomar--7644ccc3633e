module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
@[expose] public section
namespace PrimeShifts
open MeasureTheory FourierTransform
open scoped SchwartzMap FourierTransform

/-- Fourier transform of a Schwartz function, expressed in ordinary
coordinate space rather than the equivalent Euclidean-space presentation. -/
noncomputable def coordinateFourierTransform {m : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) : 𝓢((Fin m → ℝ), ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm (𝓕 f)

/-- Fourier inversion on coordinate space. Mathlib's normalization has
phase 2π, kept explicit for the subsequent rescaling to the paper's y. -/
theorem coordinate_fourier_inversion {m : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (x : Fin m → ℝ) :
    f (WithLp.toLp 2 x) =
      ∫ y : Fin m → ℝ,
        Complex.exp (((2 * Real.pi *
          inner ℝ (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin m)) (WithLp.toLp 2 x) : ℝ) : ℂ) * Complex.I) *
        coordinateFourierTransform f y := by
  have hinv : (𝓕⁻ (𝓕 f) : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) = f := FourierTransform.fourierInv_fourier_eq f
  have hv := congrArg (fun g : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) => g (WithLp.toLp 2 x)) hinv
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hv
  rw [← hv]
  have hmp := PiLp.volume_preserving_toLp (Fin m)
  rw [← hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurableEmbedding]
  simp only [coordinateFourierTransform, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, smul_eq_mul]
  rfl

#print axioms coordinate_fourier_inversion
end PrimeShifts
