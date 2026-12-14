module
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Calculus.ParametricIntegral
@[expose] public section
namespace PrimeShifts
open MeasureTheory Filter
open scoped SchwartzMap Topology

noncomputable def coordinatePhaseIntegral {m : ℕ} (W : 𝓢((Fin m → ℝ), ℂ))
    (i : Fin m) (t : ℝ) : ℂ :=
  ∫ y, Complex.exp ((-(Complex.I * (y i : ℂ))) * (t : ℂ)) * W y

/-- A Schwartz frequency weight admits differentiation under the Fourier
integral in any coordinate direction, with the paper's unit normalization. -/
theorem coordinatePhaseIntegral_hasDerivAt {m : ℕ} (W : 𝓢((Fin m → ℝ), ℂ))
    (i : Fin m) (t : ℝ) :
    HasDerivAt (coordinatePhaseIntegral W i)
      (∫ y, (-(Complex.I * (y i : ℂ))) *
        Complex.exp ((-(Complex.I * (y i : ℂ))) * (t : ℂ)) * W y) t := by
  let F : ℝ → (Fin m → ℝ) → ℂ := fun x y =>
    Complex.exp ((-(Complex.I * (y i : ℂ))) * (x : ℂ)) * W y
  let F' : ℝ → (Fin m → ℝ) → ℂ := fun x y =>
    (-(Complex.I * (y i : ℂ))) * Complex.exp ((-(Complex.I * (y i : ℂ))) * (x : ℂ)) * W y
  let B : (Fin m → ℝ) → ℝ := fun y => ‖y‖ * ‖W y‖
  have hexp (x : ℝ) (y : Fin m → ℝ) :
      ‖Complex.exp ((-(Complex.I * (y i : ℂ))) * (x : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hFint : Integrable (F t) volume := by
    apply (W.integrable (μ := volume)).norm.mono'
    · dsimp [F]
      fun_prop
    · filter_upwards with y
      dsimp [F]
      rw [norm_mul, hexp, one_mul]
  have hB : Integrable B volume := by
    simpa [B] using W.integrable_pow_mul volume 1
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := B) (s := Set.univ) (x₀ := t)
    (by simp) (by filter_upwards with x; dsimp [F]; fun_prop) hFint
    (by dsimp [F']; fun_prop)
    (by
      filter_upwards with y
      intro x hx
      dsimp [F', B]
      rw [norm_mul, norm_mul, hexp, mul_one]
      have hcoord : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
      simp only [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hcoord (norm_nonneg _))
    hB
    (by
      filter_upwards with y
      intro x hx
      dsimp [F, F']
      have hc := (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-(Complex.I * (y i : ℂ)))
      have he := hc.cexp
      convert he.mul_const (W y) using 1 <;> simp [mul_comm])
  exact hderiv.2

/-- The singleton kernel corresponds to value minus the coordinate derivative
of the unit-phase Fourier integral at zero. -/
theorem singleton_fourier_boundary {m : ℕ} (W : 𝓢((Fin m → ℝ), ℂ)) (i : Fin m) :
    (∫ y, W y * (1 + Complex.I * (y i : ℂ))) =
      coordinatePhaseIntegral W i 0 - deriv (coordinatePhaseIntegral W i) 0 := by
  have hlin : Integrable (fun y => (-(Complex.I * (y i : ℂ))) * W y) volume := by
    apply (W.integrable_pow_mul volume 1).mono'
    · fun_prop
    · filter_upwards with y
      rw [norm_mul]
      have hc : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
      simp only [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      simpa using mul_le_mul_of_nonneg_right hc (norm_nonneg (W y))
  have hd := (coordinatePhaseIntegral_hasDerivAt W i 0).deriv
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hd
  have hzero : coordinatePhaseIntegral W i 0 = ∫ y, W y := by
    simp [coordinatePhaseIntegral]
  rw [hzero, hd, ← integral_sub (W.integrable (μ := volume)) hlin]
  apply integral_congr_ae
  filter_upwards with y
  ring

#print axioms singleton_fourier_boundary
#print axioms coordinatePhaseIntegral_hasDerivAt
end PrimeShifts
