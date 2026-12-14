module
public import Goldbach.IntegerPrimorialExchange
@[expose] public section
namespace GoldbachEvenClasses
open MeasureTheory
open scoped SchwartzMap

/-- The primorial-restricted divisor series is continuous in frequency and
its Schwartz-weighted form is integrable. -/
theorem integerPrimorialDivisorSeries_integrable {m : ℕ}
    (μ : Measure (Fin m → ℝ)) [Measure.HasTemperateGrowth μ]
    (W : 𝓢((Fin m → ℝ), ℂ)) (h : Fin m → ℤ) (S : Finset ℕ) (L : ℝ) (hL : 0 < L) :
    Integrable (fun y => W y * (∑' d : Fin m → ℕ, integerPrimorialDivisorFourierTerm h
      (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) S d)) μ := by
  classical
  let s : (Fin m → ℝ) → Fin m → ℂ := fun y i => (1+Complex.I*(y i:ℂ))/(L:ℂ)
  let s₀ : Fin m → ℂ := fun _ => (1:ℂ)/(L:ℂ)
  let a : (Fin m → ℕ) → ℝ := fun d => ‖integerPrimorialDivisorFourierTerm h s₀ S d‖
  have ha : Summable a := by
    apply integerPrimorialTerm_summable_norm h S s₀ (1/L) (one_div_pos.mpr hL)
    intro i
    dsimp [s₀]
    rw [Complex.div_ofReal_re]
    simp
  have hn (d : Fin m → ℕ) (y : Fin m → ℝ) : ‖integerPrimorialDivisorFourierTerm h (s y) S d‖ = a d := by
    dsimp [s, a, s₀]
    exact integerPrimorialTerm_norm_fourierLine h S d L hL y
  have hc : Continuous (fun y => ∑' d, integerPrimorialDivisorFourierTerm h (s y) S d) := by
    apply continuous_tsum (fun d => integerPrimorialTerm_continuous_fourierLine h S d L) ha
    intro d y
    exact (hn d y).le
  have hs (y : Fin m → ℝ) : Summable (fun d => ‖integerPrimorialDivisorFourierTerm h (s y) S d‖) := by
    convert ha using 1
    funext d
    exact hn d y
  have hbound (y : Fin m → ℝ) : ‖∑' d, integerPrimorialDivisorFourierTerm h (s y) S d‖ ≤ ∑' d, a d := by
    calc
      _ ≤ ∑' d, ‖integerPrimorialDivisorFourierTerm h (s y) S d‖ := norm_tsum_le_tsum_norm (hs y)
      _ = _ := by congr 1; funext d; exact hn d y
  apply ((W.integrable (μ := μ)).norm.mul_const (∑' d, a d)).mono'
  · exact (W.continuous.mul hc).aestronglyMeasurable
  · filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbound y) (norm_nonneg _)


#print axioms integerPrimorialDivisorSeries_integrable
end GoldbachEvenClasses
