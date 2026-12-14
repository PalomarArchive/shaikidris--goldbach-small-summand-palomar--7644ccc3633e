module
public import MomentFourierShift
public import CorrelationFourierNormalized
@[expose] public section
namespace PrimeShifts
open MeasureTheory
open scoped SchwartzMap

/-- The shifted one-coordinate phase is exactly the paper's Fourier inversion
on a coordinate line through v. -/
theorem coordinate_fourier_shifted_line {m : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    ∃ W : 𝓢((Fin m → ℝ), ℂ), ∀ (v : Fin m → ℝ) (i : Fin m) (t : ℝ),
      coordinatePhaseIntegral (shiftedFrequencyWeight W v) i t =
        f (WithLp.toLp 2 (fun q => v q + if q = i then t else 0)) := by
  classical
  obtain ⟨W, hW⟩ := coordinate_fourier_negative_phase f
  refine ⟨W, ?_⟩
  intro v i t
  rw [hW]
  unfold coordinatePhaseIntegral
  apply integral_congr_ae
  filter_upwards with y
  rw [shiftedFrequencyWeight_apply]
  unfold coordinateModulation
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp [Finset.sum_add_distrib, add_mul, ite_mul]
  push_cast
  have hs : (∑ q, (y q : ℂ) * (v q : ℂ)) = ∑ q, (v q : ℂ) * (y q : ℂ) := by
    apply Finset.sum_congr rfl
    intro q hq
    ring
  rw [hs]
  ring

/-- For one common Schwartz Fourier weight, the singleton factor evaluates to
the value minus the coordinate-line derivative of the actual test. -/
theorem singleton_factor_test_derivative {m : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    ∃ W : 𝓢((Fin m → ℝ), ℂ), ∀ (v : Fin m → ℝ) (i : Fin m),
      (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ))) =
      f (WithLp.toLp 2 v) -
        deriv (fun t : ℝ => f (WithLp.toLp 2 (fun q => v q + if q = i then t else 0))) 0 := by
  obtain ⟨W, hW⟩ := coordinate_fourier_shifted_line f
  refine ⟨W, ?_⟩
  intro v i
  have hf : coordinatePhaseIntegral (shiftedFrequencyWeight W v) i =
      (fun t : ℝ => f (WithLp.toLp 2 (fun q => v q + if q = i then t else 0))) :=
    funext (hW v i)
  have hh := singleton_fourier_shifted_boundary W v i
  rw [hf] at hh
  simpa using hh

#print axioms singleton_factor_test_derivative
#print axioms coordinate_fourier_shifted_line
end PrimeShifts
