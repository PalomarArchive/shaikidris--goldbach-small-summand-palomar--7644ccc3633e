module
public import CorrelationAbsolutePolynomial
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
@[expose] public section

namespace PrimeShifts
open MeasureTheory Filter
open scoped Topology
open scoped SchwartzMap

/-- A Schwartz-weighted integrand with uniform pointwise envelope A has a
polynomially decaying integral outside a norm ball. -/
theorem schwartz_integral_tail_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [Measure.HasTemperateGrowth μ] (W : 𝓢(E, ℂ))
    (F : E → ℂ) (A R : ℝ) (k : ℕ) (hA : 0 ≤ A) (hR : 0 < R)
    (hF : ∀ x, ‖F x‖ ≤ A * ‖W x‖) :
    ‖∫ x, (if R ≤ ‖x‖ then F x else 0) ∂μ‖ ≤
      (A/R^k) * ∫ x, ‖x‖^k * ‖W x‖ ∂μ := by
  classical
  have hden : 0 < R^k := pow_pos hR _
  have hweight : Integrable (fun x => (A/R^k) * (‖x‖^k * ‖W x‖)) μ :=
    (W.integrable_pow_mul μ k).const_mul _
  have hpoint (x : E) : ‖(if R ≤ ‖x‖ then F x else 0)‖ ≤
      (A/R^k) * (‖x‖^k * ‖W x‖) := by
    by_cases hx : R ≤ ‖x‖
    · simp only [hx, ↓reduceIte]
      have hp : R^k ≤ ‖x‖^k := pow_le_pow_left₀ hR.le hx k
      calc
        _ ≤ A * ‖W x‖ := hF x
        _ = (A*‖W x‖*R^k) / R^k := by field_simp
        _ ≤ (A*‖W x‖*‖x‖^k) / R^k :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (mul_nonneg hA (norm_nonneg (W x)))) hden.le
        _ = _ := by ring
    · simp only [hx, ↓reduceIte, norm_zero]
      positivity
  calc
    _ ≤ ∫ x, (A/R^k) * (‖x‖^k * ‖W x‖) ∂μ :=
      norm_integral_le_of_norm_le hweight (Filter.Eventually.of_forall hpoint)
    _ = _ := by rw [integral_const_mul]

/-- The weighted ordinary divisor series contributes O(L^(-M)) outside
the retained Fourier box, for every fixed M. -/
theorem divisorFourierSeries_schwartz_tail (m M : ℕ)
    (μ : Measure (Fin m → ℝ)) [Measure.HasTemperateGrowth μ]
    (W : 𝓢((Fin m → ℝ), ℂ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ h : Fin m → ℤ,
      ‖∫ y, (if Real.sqrt L ≤ ‖y‖ then
          W y * (∑' d : Fin m → ℕ, divisorFourierTerm h
            (fun i => (1 + Complex.I * (y i : ℂ)) / (L : ℂ)) d)
        else 0) ∂μ‖ ≤
        (C^(2^(m+1) : ℕ) *
          ∫ y, ‖y‖^(2*((2^(m+1) : ℕ)+M)) * ‖W y‖ ∂μ) / L^M := by
  classical
  obtain ⟨C, hC, hbound⟩ := divisorFourierTerm_absolute_fourierLine m
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (1:ℝ)] with L hboundL hL
  intro h
  have hL0 : 0 < L := by linarith
  have hR : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
  let N : ℕ := 2^(m+1)
  let s : (Fin m → ℝ) → Fin m → ℂ := fun y i =>
    (1+Complex.I*(y i:ℂ))/(L:ℂ)
  have hsum (y : Fin m → ℝ) : Summable (fun d => ‖divisorFourierTerm h (s y) d‖) := by
    apply divisorFourierTerm_summable_norm h (s y) (1/L) (one_div_pos.mpr hL0)
    intro i
    dsimp [s]
    rw [Complex.div_ofReal_re]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
    exact le_rfl
  let F : (Fin m → ℝ) → ℂ := fun y => W y * (∑' d, divisorFourierTerm h (s y) d)
  have hA : 0 ≤ (C*L)^N := by positivity
  have hF (y : Fin m → ℝ) : ‖F y‖ ≤ (C*L)^N * ‖W y‖ := by
    dsimp [F]
    rw [norm_mul]
    calc
      _ ≤ ‖W y‖ * (∑' d, ‖divisorFourierTerm h (s y) d‖) :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hsum y)) (norm_nonneg _)
      _ ≤ ‖W y‖ * (C*L)^N := mul_le_mul_of_nonneg_left (hboundL h y) (norm_nonneg _)
      _ = _ := by ring
  have hb := schwartz_integral_tail_bound μ W F ((C*L)^N) (Real.sqrt L) (2*(N+M)) hA hR hF
  have hpow : (Real.sqrt L)^(2*(N+M)) = L^(N+M) := by
    rw [pow_mul, Real.sq_sqrt hL0.le]
  have hratio : (C*L)^N / (Real.sqrt L)^(2*(N+M)) = C^N/L^M := by
    rw [hpow, mul_pow, pow_add]
    field_simp
  rw [hratio] at hb
  change _ ≤ C^N * (∫ y, ‖y‖^(2*(N+M)) * ‖W y‖ ∂μ) / L^M
  convert hb using 1; ring

#print axioms divisorFourierSeries_schwartz_tail
#print axioms schwartz_integral_tail_bound
end PrimeShifts
