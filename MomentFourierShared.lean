module
public import MomentFourierBridge
@[expose] public section
namespace PrimeShifts
open MeasureTheory
open scoped SchwartzMap

/-- Shifting one coordinate in the test point is the same as multiplying the
frequency weight by the corresponding unit-frequency phase. -/
theorem coordinatePhaseIntegral_shift {m : ℕ} (W : 𝓢((Fin m → ℝ), ℂ))
    (v : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    coordinatePhaseIntegral (shiftedFrequencyWeight W v) i t =
      ∫ y, coordinateModulation (fun q => v q + if q = i then t else 0) y * W y := by
  classical
  unfold coordinatePhaseIntegral
  apply integral_congr_ae
  filter_upwards with y
  rw [shiftedFrequencyWeight_apply]
  unfold coordinateModulation
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  simp [Finset.sum_add_distrib, mul_add, mul_ite]
  push_cast
  ring

/-- Any weight satisfying the unit-phase representation yields the singleton
factor identity; the weight is not reselected. -/
theorem singleton_factor_from_representation {m : ℕ}
    (G : (Fin m → ℝ) → ℂ) (W : 𝓢((Fin m → ℝ), ℂ))
    (hrep : ∀ v, G v = ∫ y, coordinateModulation v y * W y)
    (v : Fin m → ℝ) (i : Fin m) :
    (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ))) =
      G v - deriv (fun t : ℝ => G (fun q => v q + if q = i then t else 0)) 0 := by
  have hf : coordinatePhaseIntegral (shiftedFrequencyWeight W v) i =
      (fun t : ℝ => G (fun q => v q + if q = i then t else 0)) := by
    funext t
    rw [coordinatePhaseIntegral_shift, hrep]
  have hh := singleton_fourier_shifted_boundary W v i
  rw [hf] at hh
  simpa using hh

#print axioms coordinatePhaseIntegral_shift
#print axioms singleton_factor_from_representation
end PrimeShifts
