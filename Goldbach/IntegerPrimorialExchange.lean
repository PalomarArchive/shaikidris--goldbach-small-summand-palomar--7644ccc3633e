module
public import Goldbach.IntegerPrimorialSeries
public import Goldbach.IntegerFourierTerm
public import CorrelationFourierExchange
@[expose] public section

namespace GoldbachEvenClasses
open MeasureTheory PrimeShifts
open scoped Topology SchwartzMap

/-- The norm of a primorial-restricted term is constant along the Fourier line. -/
theorem integerPrimorialTerm_norm_fourierLine {m : ℕ} (h : Fin m → ℤ) (S : Finset ℕ)
    (d : Fin m → ℕ) (L : ℝ) (hL : 0 < L) (y : Fin m → ℝ) :
    ‖integerPrimorialDivisorFourierTerm h (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) S d‖ =
      ‖integerPrimorialDivisorFourierTerm h (fun _ => (1:ℂ)/(L:ℂ)) S d‖ := by
  classical
  unfold integerPrimorialDivisorFourierTerm
  split_ifs
  · exact integerDivisorFourierTerm_norm_fourierLine h d L hL y
  · rfl

/-- Each primorial-restricted term is continuous in Fourier frequencies. -/
theorem integerPrimorialTerm_continuous_fourierLine {m : ℕ} (h : Fin m → ℤ) (S : Finset ℕ)
    (d : Fin m → ℕ) (L : ℝ) :
    Continuous (fun y : Fin m → ℝ => integerPrimorialDivisorFourierTerm h
      (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) S d) := by
  classical
  by_cases hd : ∀ i, ∀ p ∈ S, ¬p ∣ d i
  · have heq : (fun y : Fin m → ℝ => integerPrimorialDivisorFourierTerm h
        (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) S d) =
        (fun y => integerDivisorFourierTerm h (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) d) := by
      funext y
      unfold integerPrimorialDivisorFourierTerm
      split_ifs; rfl
    rw [heq]
    exact integerDivisorFourierTerm_continuous_fourierLine h d L
  · have heq : (fun y : Fin m → ℝ => integerPrimorialDivisorFourierTerm h
        (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) S d) = fun _ => 0 := by
      funext y
      unfold integerPrimorialDivisorFourierTerm
      split_ifs; rfl
    rw [heq]
    exact continuous_const

/-- Primorial-restricted divisor terms remain absolutely summable. -/
theorem integerPrimorialTerm_summable_norm {m : ℕ} (h : Fin m → ℤ) (S : Finset ℕ)
    (s : Fin m → ℂ) (σ : ℝ) (hσ : 0 < σ) (hs : ∀ i, σ ≤ (s i).re) :
    Summable (fun d : Fin m → ℕ => ‖integerPrimorialDivisorFourierTerm h s S d‖) := by
  classical
  apply (integerDivisorFourierTerm_summable_norm h s σ hσ hs).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro d
  unfold integerPrimorialDivisorFourierTerm
  split_ifs <;> simp

/-- The primorial-restricted series and a Schwartz-weighted Fourier integral
may be exchanged with all summability and measurability obligations proved. -/
theorem integerPrimorialDivisorSeries_integral_exchange {m : ℕ}
    (μ : Measure (Fin m → ℝ)) [Measure.HasTemperateGrowth μ]
    (W : 𝓢((Fin m → ℝ), ℂ)) (h : Fin m → ℤ) (S : Finset ℕ) (L : ℝ) (hL : 0 < L) :
    (∑' d : Fin m → ℕ, ∫ y, W y * integerPrimorialDivisorFourierTerm h
        (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) S d ∂μ) =
      ∫ y, W y * (∑' d : Fin m → ℕ, integerPrimorialDivisorFourierTerm h
        (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) S d) ∂μ := by
  classical
  let s : (Fin m → ℝ) → Fin m → ℂ := fun y i => (1+Complex.I*(y i:ℂ))/(L:ℂ)
  let s₀ : Fin m → ℂ := fun _ => (1:ℂ)/(L:ℂ)
  let a : (Fin m → ℕ) → ℝ := fun d => ‖integerPrimorialDivisorFourierTerm h s₀ S d‖
  let F : (Fin m → ℕ) → (Fin m → ℝ) → ℂ := fun d y => W y * integerPrimorialDivisorFourierTerm h (s y) S d
  have ha : Summable a := by
    apply integerPrimorialTerm_summable_norm h S s₀ (1/L) (one_div_pos.mpr hL)
    intro i
    dsimp [s₀]
    rw [Complex.div_ofReal_re]
    simp
  have hnorm (d : Fin m → ℕ) (y : Fin m → ℝ) : ‖F d y‖ = ‖W y‖ * a d := by
    dsimp [F, a, s, s₀]
    rw [norm_mul, integerPrimorialTerm_norm_fourierLine h S d L hL y]
  have hF (d : Fin m → ℕ) : Integrable (F d) μ := by
    apply ((W.integrable (μ := μ)).norm.mul_const (a d)).mono'
    · exact (W.continuous.mul (integerPrimorialTerm_continuous_fourierLine h S d L)).aestronglyMeasurable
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

#print axioms integerPrimorialDivisorSeries_integral_exchange
end GoldbachEvenClasses
