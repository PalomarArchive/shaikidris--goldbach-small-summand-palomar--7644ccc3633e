module
public import CorrelationBoxTail
@[expose] public section

namespace PrimeShifts
open Finset MeasureTheory
open scoped SchwartzMap

/-- The rational repeated-coordinate kernel appearing in the paper. -/
noncomputable def repeatedCoordinateKernel {m : ℕ} (h : Fin m → ℤ) (y : Fin m → ℝ) : ℂ :=
  ∏ U ∈ shiftSubsetFamily h,
    (∑ i ∈ U, (1+Complex.I*(y i:ℂ))) ^ (-((-1:ℤ)^U.card))

/-- Every denominator is bounded away from zero, while numerators have at
most polynomial growth in the frequency norm. -/
theorem repeatedCoordinateKernel_norm_bound {m : ℕ} (h : Fin m → ℤ) (y : Fin m → ℝ) :
    ‖repeatedCoordinateKernel h y‖ ≤
      (((m:ℝ)+1) * (1+‖y‖))^(2^m : ℕ) := by
  classical
  let T := shiftSubsetFamily h
  let b : ℝ := ((m:ℝ)+1) * (1+‖y‖)
  have hb : 1 ≤ b := by dsimp [b]; have := norm_nonneg y; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hcard : T.card ≤ 2^m := by
    have hs : T ⊆ (Finset.univ : Finset (Fin m)).powerset := by
      intro U hU
      simp
    have hh := Finset.card_le_card hs
    simpa [T] using hh
  have hterm (U : Finset (Fin m)) (hU : U ∈ T) :
      ‖(∑ i ∈ U, (1+Complex.I*(y i:ℂ))) ^ (-((-1:ℤ)^U.card))‖ ≤ b := by
    have hne : U.Nonempty := by
      have hh : ∃ i ∈ U, ∀ j ∈ U, h j = h i := by
        simpa [T, shiftSubsetFamily] using hU
      obtain ⟨i, hi, _⟩ := hh
      exact ⟨i, hi⟩
    let z : ℂ := ∑ i ∈ U, (1+Complex.I*(y i:ℂ))
    have hre : 1 ≤ z.re := by
      dsimp [z]
      simp only [Complex.re_sum, Complex.add_re, Complex.one_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, mul_zero, sub_self, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.card_pos.mpr hne
    have hnormlow : 1 ≤ ‖z‖ := hre.trans (Complex.re_le_norm z)
    have hnorm : ‖z‖ ≤ b := by
      dsimp [z]
      calc
        _ ≤ ∑ i ∈ U, ‖(1:ℂ)+Complex.I*(y i:ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ U, (1+‖y‖) := by
          apply Finset.sum_le_sum
          intro i hi
          have hcoord : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
          have ht := norm_add_le (1:ℂ) (Complex.I*(y i:ℂ))
          simp only [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at ht
          linarith
        _ = (U.card:ℝ)*(1+‖y‖) := by simp; ring
        _ ≤ b := by
          dsimp [b]
          have hu : (U.card:ℝ) ≤ m := by
            have hh : U.card ≤ m := by simpa using Finset.card_le_univ U
            exact_mod_cast hh
          have hy : 0 ≤ 1+‖y‖ := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hu hy]
    change ‖z ^ (-((-1:ℤ)^U.card))‖ ≤ b
    by_cases he : Even U.card
    · have hs : (-1:ℤ)^U.card = 1 := he.neg_one_pow
      have hinv : ‖z‖⁻¹ ≤ 1 := (inv_le_one₀ (by linarith : 0 < ‖z‖)).2 hnormlow
      simpa [hs] using hinv.trans hb
    · have hs : (-1:ℤ)^U.card = -1 := (Nat.not_even_iff_odd.mp he).neg_one_pow
      simp only [hs, neg_neg, zpow_one]
      exact hnorm
  unfold repeatedCoordinateKernel
  change ‖∏ U ∈ T, (∑ i ∈ U, (1+Complex.I*(y i:ℂ))) ^ (-((-1:ℤ)^U.card))‖ ≤ b^(2^m)
  rw [Complex.norm_prod]
  calc
    _ ≤ ∏ _U ∈ T, b := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hterm
    _ = b^T.card := by simp
    _ ≤ b^(2^m) := pow_le_pow_right₀ hb hcard

/-- The repeated-coordinate kernel is continuous; no denominator vanishes. -/
theorem repeatedCoordinateKernel_continuous {m : ℕ} (h : Fin m → ℤ) :
    Continuous (repeatedCoordinateKernel h) := by
  classical
  unfold repeatedCoordinateKernel
  apply continuous_finsetProd
  intro U hU
  have hne : U.Nonempty := by
    have hh : ∃ i ∈ U, ∀ j ∈ U, h j = h i := by
      simpa [shiftSubsetFamily] using hU
    obtain ⟨i, hi, _⟩ := hh
    exact ⟨i, hi⟩
  have hsum : Continuous (fun y : Fin m → ℝ => ∑ i ∈ U, (1+Complex.I*(y i:ℂ))) := by
    fun_prop
  apply hsum.zpow₀
  intro y
  left
  have hre : 1 ≤ (∑ i ∈ U, (1+Complex.I*(y i:ℂ))).re := by
    simp only [Complex.re_sum, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_self, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_pos.mpr hne
  intro hz
  rw [hz, Complex.zero_re] at hre
  linarith

/-- Multiplying the repeated-coordinate kernel by a Schwartz transform
produces an absolutely integrable function. -/
theorem repeatedCoordinateKernel_schwartz_integrable {m : ℕ}
    (μ : Measure (Fin m → ℝ)) [Measure.HasTemperateGrowth μ]
    (W : 𝓢((Fin m → ℝ), ℂ)) (h : Fin m → ℤ) :
    Integrable (fun y => W y * repeatedCoordinateKernel h y) μ := by
  classical
  let N : ℕ := 2^m
  let C : ℝ := ((m:ℝ)+1)^N * (2:ℝ)^N
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hW : Integrable (fun y => ‖W y‖ + ‖y‖^N * ‖W y‖) μ :=
    (W.integrable (μ := μ)).norm.add (W.integrable_pow_mul μ N)
  have hmajor : Integrable (fun y => C * (‖W y‖ + ‖y‖^N * ‖W y‖)) μ := hW.const_mul C
  apply hmajor.mono'
  · exact (W.continuous.mul (repeatedCoordinateKernel_continuous h)).aestronglyMeasurable
  · filter_upwards with y
    have hx : 0 ≤ ‖y‖ := norm_nonneg _
    have haux := add_pow_le (show (0:ℝ) ≤ 1 by norm_num) hx N
    simp only [one_pow] at haux
    have hpow : (2:ℝ)^(N-1) ≤ (2:ℝ)^N := pow_le_pow_right₀ (by norm_num) (Nat.sub_le N 1)
    have hcoef : 0 ≤ (1 + ‖y‖^N) := by positivity
    have hsimp : (1+‖y‖)^N ≤ (2:ℝ)^N * (1+‖y‖^N) :=
      haux.trans (mul_le_mul_of_nonneg_right hpow hcoef)
    have hk := repeatedCoordinateKernel_norm_bound h y
    change ‖repeatedCoordinateKernel h y‖ ≤ (((m:ℝ)+1)*(1+‖y‖))^N at hk
    rw [mul_pow] at hk
    have hkernel : ‖repeatedCoordinateKernel h y‖ ≤ C * (1+‖y‖^N) := by
      dsimp [C]
      exact hk.trans (by nlinarith [mul_le_mul_of_nonneg_left hsimp (show (0:ℝ) ≤ ((m:ℝ)+1)^N by positivity)])
    rw [norm_mul]
    have ht := mul_le_mul_of_nonneg_left hkernel (norm_nonneg (W y))
    nlinarith

#print axioms repeatedCoordinateKernel_schwartz_integrable
#print axioms repeatedCoordinateKernel_continuous
#print axioms repeatedCoordinateKernel_norm_bound
end PrimeShifts
