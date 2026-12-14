module
public import Goldbach.IntegerPrimorialExchange
public import Goldbach.IntegerAbsolutePolynomial
public import CorrelationBoxTail
@[expose] public section
namespace GoldbachEvenClasses
open MeasureTheory Filter PrimeShifts
open scoped Topology SchwartzMap

/-- The weighted primorial-restricted divisor series contributes O(L^(-M)) outside
the retained Fourier box, for every fixed M. -/
theorem integerPrimorialDivisorSeries_box_tail (m M : ℕ)
    (μ : Measure (Fin m → ℝ)) [Measure.HasTemperateGrowth μ]
    (W : 𝓢((Fin m → ℝ), ℂ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h : Fin m → ℤ) (S : Finset ℕ),
      ‖∫ y, (if ∃ i, Real.sqrt L < |y i| then
          W y * (∑' d : Fin m → ℕ, integerPrimorialDivisorFourierTerm h
            (fun i => (1 + Complex.I * (y i : ℂ)) / (L : ℂ)) S d)
        else 0) ∂μ‖ ≤
        (C^(2^(m+1) : ℕ) *
          ∫ y, ‖y‖^(2*((2^(m+1) : ℕ)+M)) * ‖W y‖ ∂μ) / L^M := by
  classical
  obtain ⟨C, hC, hbound⟩ := integerDivisorFourierTerm_absolute_fourierLine m
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (1:ℝ)] with L hboundL hL
  intro h S
  have hL0 : 0 < L := by linarith
  have hR : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
  let N : ℕ := 2^(m+1)
  let s : (Fin m → ℝ) → Fin m → ℂ := fun y i =>
    (1+Complex.I*(y i:ℂ))/(L:ℂ)
  have hsum (y : Fin m → ℝ) : Summable (fun d => ‖integerPrimorialDivisorFourierTerm h (s y) S d‖) := by
    apply integerPrimorialTerm_summable_norm h S (s y) (1/L) (one_div_pos.mpr hL0)
    intro i
    dsimp [s]
    rw [Complex.div_ofReal_re]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
    exact le_rfl
  let F : (Fin m → ℝ) → ℂ := fun y => W y * (∑' d, integerPrimorialDivisorFourierTerm h (s y) S d)
  have hA : 0 ≤ (C*L)^N := by positivity
  have hF (y : Fin m → ℝ) : ‖F y‖ ≤ (C*L)^N * ‖W y‖ := by
    dsimp [F]
    rw [norm_mul]
    calc
      _ ≤ ‖W y‖ * (∑' d, ‖integerPrimorialDivisorFourierTerm h (s y) S d‖) :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hsum y)) (norm_nonneg _)
      _ ≤ ‖W y‖ * (∑' d, ‖integerDivisorFourierTerm h (s y) d‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have ho : Summable (fun d => ‖integerDivisorFourierTerm h (s y) d‖) := by
          apply integerDivisorFourierTerm_summable_norm h (s y) (1/L) (one_div_pos.mpr hL0)
          intro i
          dsimp [s]
          rw [Complex.div_ofReal_re]
          simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re,
            Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
          exact le_rfl
        apply Summable.tsum_le_tsum _ (hsum y) ho
        intro d
        unfold integerPrimorialDivisorFourierTerm
        split_ifs <;> simp
      _ ≤ ‖W y‖ * (C*L)^N := mul_le_mul_of_nonneg_left (hboundL h y) (norm_nonneg _)
      _ = _ := by ring
  have hb := schwartz_integral_box_tail_bound μ W F ((C*L)^N) (Real.sqrt L) (2*(N+M)) hA hR hF
  have hpow : (Real.sqrt L)^(2*(N+M)) = L^(N+M) := by
    rw [pow_mul, Real.sq_sqrt hL0.le]
  have hratio : (C*L)^N / (Real.sqrt L)^(2*(N+M)) = C^N/L^M := by
    rw [hpow, mul_pow, pow_add]
    field_simp
  rw [hratio] at hb
  change _ ≤ C^N * (∫ y, ‖y‖^(2*(N+M)) * ‖W y‖ ∂μ) / L^M
  convert hb using 1; ring


#print axioms integerPrimorialDivisorSeries_box_tail
end GoldbachEvenClasses
