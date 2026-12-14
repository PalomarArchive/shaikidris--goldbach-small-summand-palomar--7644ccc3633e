module
public import CorrelationFourierInversion
@[expose] public section
namespace PrimeShifts
open MeasureTheory FourierTransform
open scoped SchwartzMap FourierTransform

/-- A Schwartz representation with the paper's negative unit-frequency
phase; scaling is absorbed into the Schwartz weight. -/
theorem coordinate_fourier_negative_phase {m : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    ∃ W : 𝓢((Fin m → ℝ), ℂ), ∀ x : Fin m → ℝ,
      f (WithLp.toLp 2 x) = ∫ y : Fin m → ℝ,
        Complex.exp (((-inner ℝ (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin m))
          (WithLp.toLp 2 x) : ℝ) : ℂ) * Complex.I) * W y := by
  classical
  let c : ℝ := -(2 * Real.pi)
  have hc : c ≠ 0 := by dsimp [c]; exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  let u : ℝˣ := Units.mk0 c hc
  let g : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin m)) u) f
  refine ⟨coordinateFourierTransform g, ?_⟩
  intro x
  let z : Fin m → ℝ := fun i => c⁻¹ * x i
  have hz : (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin m)) =
      c⁻¹ • (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m)) := by
    ext i
    rfl
  have hg : g (WithLp.toLp 2 z) = f (WithLp.toLp 2 x) := by
    simp only [g, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      ContinuousLinearEquiv.smulLeft_apply_apply]
    rw [hz]
    change f (c • (c⁻¹ • (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m)))) = _
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [← hg, coordinate_fourier_inversion g z]
  apply integral_congr_ae
  filter_upwards with y
  congr 2
  congr 1
  rw [hz, inner_smul_right]
  dsimp [c]
  field_simp [Real.pi_ne_zero]


#print axioms coordinate_fourier_negative_phase
end PrimeShifts
