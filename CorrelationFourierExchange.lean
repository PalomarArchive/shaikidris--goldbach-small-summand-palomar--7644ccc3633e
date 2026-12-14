module
public import CorrelationFourierTerm
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section

namespace PrimeShifts
open MeasureTheory
open scoped Topology SchwartzMap

/-- The ordinary divisor series and a Schwartz-weighted Fourier integral may
be interchanged, with no assumed summability or termwise-integrability inputs. -/
theorem divisorFourierSeries_integral_exchange {m : ℕ}
    (μ : Measure (Fin m → ℝ)) [Measure.HasTemperateGrowth μ]
    (W : 𝓢((Fin m → ℝ), ℂ)) (h : Fin m → ℤ) (L : ℝ) (hL : 0 < L) :
    (∑' d : Fin m → ℕ, ∫ y, W y * divisorFourierTerm h
        (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) d ∂μ) =
      ∫ y, W y * (∑' d : Fin m → ℕ, divisorFourierTerm h
        (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) d) ∂μ := by
  classical
  let s : (Fin m → ℝ) → Fin m → ℂ := fun y i => (1+Complex.I*(y i:ℂ))/(L:ℂ)
  let s₀ : Fin m → ℂ := fun _ => (1:ℂ)/(L:ℂ)
  let a : (Fin m → ℕ) → ℝ := fun d => ‖divisorFourierTerm h s₀ d‖
  let F : (Fin m → ℕ) → (Fin m → ℝ) → ℂ := fun d y => W y * divisorFourierTerm h (s y) d
  have ha : Summable a := by
    apply divisorFourierTerm_summable_norm h s₀ (1/L) (one_div_pos.mpr hL)
    intro i
    dsimp [s₀]
    rw [Complex.div_ofReal_re]
    simp
  have hnorm (d : Fin m → ℕ) (y : Fin m → ℝ) : ‖F d y‖ = ‖W y‖ * a d := by
    dsimp [F, a, s, s₀]
    rw [norm_mul, divisorFourierTerm_norm_fourierLine h d L hL y]
  have hF (d : Fin m → ℕ) : Integrable (F d) μ := by
    apply ((W.integrable (μ := μ)).norm.mul_const (a d)).mono'
    · have hc := divisorFourierTerm_continuous_fourierLine h d L
      exact (W.continuous.mul hc).aestronglyMeasurable
    · filter_upwards with y
      exact le_of_eq (hnorm d y)
  have hint (d : Fin m → ℕ) : (∫ y, ‖F d y‖ ∂μ) = (∫ y, ‖W y‖ ∂μ) * a d := by
    simp_rw [hnorm d]
    rw [integral_mul_const]
  have hsum : Summable (fun d => ∫ y, ‖F d y‖ ∂μ) := by
    convert ha.mul_left (∫ y, ‖W y‖ ∂μ) using 1
    funext d
    exact hint d
  have hex := integral_tsum_of_summable_integral_norm hF hsum
  change (∑' d, ∫ y, F d y ∂μ) = _
  rw [hex]
  apply integral_congr_ae
  filter_upwards with y
  dsimp [F]
  exact tsum_mul_left

#print axioms divisorFourierSeries_integral_exchange
end PrimeShifts
