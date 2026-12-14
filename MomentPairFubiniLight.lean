module
public import MomentFaceMultipliers
public import Mathlib.MeasureTheory.Integral.Prod
@[expose] public section
namespace PrimeShifts
open MeasureTheory
open scoped SchwartzMap

noncomputable def lightPairLaplaceIntegrand {m : ℕ} (W : 𝓢((Fin m → ℝ), ℂ))
    (i j : Fin m) (y : Fin m → ℝ) (x : ℝ) : ℂ :=
  W y * (((1 + Complex.I * (y i : ℂ)) * (1 + Complex.I * (y j : ℂ))) *
    Complex.exp (-((1 + Complex.I * (y i : ℂ)) + (1 + Complex.I * (y j : ℂ))) * (x : ℂ)))

/-- Absolute integrability of the pair integrand, including its full
frequency space and the positive Laplace variable. -/
theorem lightPairLaplaceIntegrand_integrable {m : ℕ} (W : 𝓢((Fin m → ℝ), ℂ)) (i j : Fin m) :
    Integrable (Function.uncurry (lightPairLaplaceIntegrand W i j))
      (volume.prod (volume.restrict (Set.Ioi 0))) := by
  let A : (Fin m → ℝ) → ℝ := fun y => 2 * (‖W y‖ + ‖y‖^2 * ‖W y‖)
  let B : ℝ → ℝ := fun x => Real.exp (-2*x)
  have hA : Integrable A volume := by
    dsimp [A]
    exact ((W.integrable (μ := volume)).norm.add (W.integrable_pow_mul volume 2)).const_mul 2
  have hB : Integrable B (volume.restrict (Set.Ioi 0)) := by
    change IntegrableOn B (Set.Ioi 0) volume
    simpa [B] using (integrableOn_exp_mul_Ioi (a := (-2 : ℝ)) (by norm_num) 0)
  apply (hA.mul_prod hB).mono'
  · unfold Function.uncurry lightPairLaplaceIntegrand
    fun_prop
  · filter_upwards with z
    rcases z with ⟨y,x⟩
    have hc (q : Fin m) : ‖(1:ℂ) + Complex.I * (y q : ℂ)‖ ≤ 1 + ‖y‖ := by
      calc
        _ ≤ ‖(1:ℂ)‖ + ‖Complex.I * (y q : ℂ)‖ := norm_add_le _ _
        _ = 1 + |y q| := by simp
        _ ≤ 1 + ‖y‖ := by gcongr; simpa [Real.norm_eq_abs] using norm_le_pi_norm y q
    have hp : ‖((1:ℂ) + Complex.I * (y i : ℂ)) * (1 + Complex.I * (y j : ℂ))‖ ≤
        2 * (1 + ‖y‖^2) := by
      rw [norm_mul]
      have h1 := hc i
      have h2 := hc j
      have hpos : 0 ≤ ‖y‖ := norm_nonneg y
      have ht := mul_le_mul h1 h2 (norm_nonneg ((1:ℂ) + Complex.I*(y j:ℂ)))
        (show 0 ≤ 1 + ‖y‖ by positivity)
      nlinarith [sq_nonneg (‖y‖ - 1)]
    have he : ‖Complex.exp (-((1 + Complex.I * (y i : ℂ)) + (1 + Complex.I * (y j : ℂ))) * (x : ℂ))‖ = Real.exp (-2*x) := by
      rw [Complex.norm_exp]
      congr 1
      simp
      ring
    dsimp [A, B, Function.uncurry, lightPairLaplaceIntegrand]
    rw [norm_mul, norm_mul, he]
    have hw : 0 ≤ ‖W y‖ := norm_nonneg _
    have hepos : 0 ≤ Real.exp (-2*x) := (Real.exp_pos _).le
    have ht := mul_le_mul_of_nonneg_left hp hw
    have ht2 := mul_le_mul_of_nonneg_right ht hepos
    nlinarith

/-- Fubini is valid for the paired Laplace/Fourier integrand. -/
theorem lightPairLaplace_fourier_swap {m : ℕ} (W : 𝓢((Fin m → ℝ), ℂ)) (i j : Fin m) :
    (∫ y, ∫ x : ℝ in Set.Ioi 0, lightPairLaplaceIntegrand W i j y x) =
      ∫ x : ℝ in Set.Ioi 0, ∫ y, lightPairLaplaceIntegrand W i j y x := by
  exact integral_integral_swap (lightPairLaplaceIntegrand_integrable W i j)


#print axioms lightPairLaplace_fourier_swap
end PrimeShifts
