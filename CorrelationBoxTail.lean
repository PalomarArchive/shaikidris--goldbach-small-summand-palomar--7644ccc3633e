module
public import CorrelationSchwartzTail
public import CorrelationPrimorialTail
@[expose] public section

namespace PrimeShifts
open MeasureTheory Filter
open scoped Topology SchwartzMap

/-- A Schwartz-weighted integrand has the same polynomial tail bound on the
complement of a coordinate box. -/
theorem schwartz_integral_box_tail_bound {m : ℕ}
    (μ : Measure (Fin m → ℝ)) [Measure.HasTemperateGrowth μ]
    (W : 𝓢((Fin m → ℝ), ℂ)) (F : (Fin m → ℝ) → ℂ)
    (A R : ℝ) (k : ℕ) (hA : 0 ≤ A) (hR : 0 < R)
    (hF : ∀ x, ‖F x‖ ≤ A * ‖W x‖) :
    ‖∫ x, (if ∃ i, R < |x i| then F x else 0) ∂μ‖ ≤
      (A/R^k) * ∫ x, ‖x‖^k * ‖W x‖ ∂μ := by
  classical
  let G : (Fin m → ℝ) → ℂ := fun x => if ∃ i, R < |x i| then F x else 0
  have hG (x : Fin m → ℝ) : ‖G x‖ ≤ A * ‖W x‖ := by
    dsimp [G]
    split_ifs
    · exact hF x
    · simp only [norm_zero]
      positivity
  have hb := schwartz_integral_tail_bound μ W G A R k hA hR hG
  have heq : (fun x => if R ≤ ‖x‖ then G x else 0) =
      (fun x => if ∃ i, R < |x i| then F x else 0) := by
    funext x
    by_cases hx : ∃ i, R < |x i|
    · obtain ⟨i, hi⟩ := hx
      have hnorm : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
      have hRnorm : R ≤ ‖x‖ := (le_of_lt hi).trans hnorm
      have hx' : ∃ i, R < |x i| := ⟨i, hi⟩
      simp [G, hx', hRnorm]
    · simp [G, hx]
  rw [heq] at hb
  exact hb


/-- The weighted ordinary divisor series contributes O(L^(-M)) outside
the retained Fourier box, for every fixed M. -/
theorem divisorFourierSeries_box_tail (m M : ℕ)
    (μ : Measure (Fin m → ℝ)) [Measure.HasTemperateGrowth μ]
    (W : 𝓢((Fin m → ℝ), ℂ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ h : Fin m → ℤ,
      ‖∫ y, (if ∃ i, Real.sqrt L < |y i| then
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
  have hb := schwartz_integral_box_tail_bound μ W F ((C*L)^N) (Real.sqrt L) (2*(N+M)) hA hR hF
  have hpow : (Real.sqrt L)^(2*(N+M)) = L^(N+M) := by
    rw [pow_mul, Real.sq_sqrt hL0.le]
  have hratio : (C*L)^N / (Real.sqrt L)^(2*(N+M)) = C^N/L^M := by
    rw [hpow, mul_pow, pow_add]
    field_simp
  rw [hratio] at hb
  change _ ≤ C^N * (∫ y, ‖y‖^(2*(N+M)) * ‖W y‖ ∂μ) / L^M
  convert hb using 1; ring

/-- The weighted primorial-restricted divisor series contributes O(L^(-M)) outside
the retained Fourier box, for every fixed M. -/
theorem primorialDivisorSeries_box_tail (m M : ℕ)
    (μ : Measure (Fin m → ℝ)) [Measure.HasTemperateGrowth μ]
    (W : 𝓢((Fin m → ℝ), ℂ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h : Fin m → ℤ) (S : Finset ℕ),
      ‖∫ y, (if ∃ i, Real.sqrt L < |y i| then
          W y * (∑' d : Fin m → ℕ, primorialDivisorFourierTerm h
            (fun i => (1 + Complex.I * (y i : ℂ)) / (L : ℂ)) S d)
        else 0) ∂μ‖ ≤
        (C^(2^(m+1) : ℕ) *
          ∫ y, ‖y‖^(2*((2^(m+1) : ℕ)+M)) * ‖W y‖ ∂μ) / L^M := by
  classical
  obtain ⟨C, hC, hbound⟩ := divisorFourierTerm_absolute_fourierLine m
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (1:ℝ)] with L hboundL hL
  intro h S
  have hL0 : 0 < L := by linarith
  have hR : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
  let N : ℕ := 2^(m+1)
  let s : (Fin m → ℝ) → Fin m → ℂ := fun y i =>
    (1+Complex.I*(y i:ℂ))/(L:ℂ)
  have hsum (y : Fin m → ℝ) : Summable (fun d => ‖primorialDivisorFourierTerm h (s y) S d‖) := by
    apply primorialTerm_summable_norm h S (s y) (1/L) (one_div_pos.mpr hL0)
    intro i
    dsimp [s]
    rw [Complex.div_ofReal_re]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
    exact le_rfl
  let F : (Fin m → ℝ) → ℂ := fun y => W y * (∑' d, primorialDivisorFourierTerm h (s y) S d)
  have hA : 0 ≤ (C*L)^N := by positivity
  have hF (y : Fin m → ℝ) : ‖F y‖ ≤ (C*L)^N * ‖W y‖ := by
    dsimp [F]
    rw [norm_mul]
    calc
      _ ≤ ‖W y‖ * (∑' d, ‖primorialDivisorFourierTerm h (s y) S d‖) :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hsum y)) (norm_nonneg _)
      _ ≤ ‖W y‖ * (∑' d, ‖divisorFourierTerm h (s y) d‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have ho : Summable (fun d => ‖divisorFourierTerm h (s y) d‖) := by
          apply divisorFourierTerm_summable_norm h (s y) (1/L) (one_div_pos.mpr hL0)
          intro i
          dsimp [s]
          rw [Complex.div_ofReal_re]
          simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re,
            Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
          exact le_rfl
        apply Summable.tsum_le_tsum _ (hsum y) ho
        intro d
        unfold primorialDivisorFourierTerm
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



#print axioms divisorFourierSeries_box_tail
#print axioms primorialDivisorSeries_box_tail
#print axioms schwartz_integral_box_tail_bound
end PrimeShifts
