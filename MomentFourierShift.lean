module
public import MomentFourierDerivative
@[expose] public section
namespace PrimeShifts
open MeasureTheory
open scoped SchwartzMap

/-- Unit-frequency modulation at a fixed point in all coordinates. -/
noncomputable def coordinateModulation {m : ℕ} (v y : Fin m → ℝ) : ℂ :=
  Complex.exp (((-(∑ q, y q * v q) : ℝ) : ℂ) * Complex.I)

theorem coordinateModulation_temperate {m : ℕ} (v : Fin m → ℝ) :
    (coordinateModulation v).HasTemperateGrowth := by
  have hg : (fun y : Fin m → ℝ => ∑ q, y q * v q).HasTemperateGrowth := by
    apply Function.HasTemperateGrowth.sum
    intro q hq
    exact ((ContinuousLinearMap.proj q : (Fin m → ℝ) →L[ℝ] ℝ)).hasTemperateGrowth.mul (Function.HasTemperateGrowth.const (v q))
  have hr : (fun y : Fin m → ℝ => -(∑ q, y q * v q)).HasTemperateGrowth := hg.neg
  exact Complex.hasTemperateGrowth_exp_mul_I.comp hr

noncomputable def shiftedFrequencyWeight {m : ℕ} (W : 𝓢((Fin m → ℝ), ℂ))
    (v : Fin m → ℝ) : 𝓢((Fin m → ℝ), ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (coordinateModulation v) W

theorem shiftedFrequencyWeight_apply {m : ℕ} (W : 𝓢((Fin m → ℝ), ℂ))
    (v y : Fin m → ℝ) : shiftedFrequencyWeight W v y = coordinateModulation v y * W y := by
  simp [shiftedFrequencyWeight, coordinateModulation_temperate, smul_eq_mul]

/-- The singleton boundary identity survives an arbitrary fixed modulation in
all coordinates. -/
theorem singleton_fourier_shifted_boundary {m : ℕ} (W : 𝓢((Fin m → ℝ), ℂ))
    (v : Fin m → ℝ) (i : Fin m) :
    (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ))) =
      coordinatePhaseIntegral (shiftedFrequencyWeight W v) i 0 -
      deriv (coordinatePhaseIntegral (shiftedFrequencyWeight W v) i) 0 := by
  simpa only [shiftedFrequencyWeight_apply] using
    singleton_fourier_boundary (shiftedFrequencyWeight W v) i

#print axioms coordinateModulation_temperate
#print axioms shiftedFrequencyWeight_apply
#print axioms singleton_fourier_shifted_boundary
end PrimeShifts
