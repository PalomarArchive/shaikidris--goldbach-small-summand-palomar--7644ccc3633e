module
public import PrimorialErrorAbsorb
public import Goldbach.IntegerPrimorialBoxUniform
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory PrimeShifts
open scoped Topology SchwartzMap

/-- The primorial retained-box estimate in relative-error form. -/
theorem integerPrimorialDivisorSeries_box_relative (m : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (μ : Measure (Fin m → ℝ)) [Measure.HasTemperateGrowth μ]
    (W : 𝓢((Fin m → ℝ), ℂ)) :
    ∃ C₀ C₁ C₂ Cw : ℝ, ∃ N : ℕ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ Cw ∧
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin m → ℤ) (D : ℤ) (K : ℕ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L →
      (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) → 3 ≤ K → 1 ≤ Real.log K → K ≤ ⌈L⌉₊ →
      Real.log (2*(D:ℝ)) ≤ A*K →
      let E : ℝ := C₀ / Real.log K
      let H : ℝ := C₁ * (Real.log L)^N / Real.sqrt L
      let V : ℝ := C₂ / Real.sqrt L
      let B : ℂ := ((primorial K : ℂ) / (Nat.totient (primorial K) : ℂ)) ^ (shiftValues h).card
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      ‖∫ y, (if ∀ i, |y i| ≤ Real.sqrt L then
        W y * ((∑' d : Fin m → ℕ, if ∀ i, (d i).Coprime (primorial K) then
          integerDivisorFourierTerm h (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) d else 0) -
          scale*B*repeatedCoordinateKernel h y) else 0) ∂μ‖ ≤
        ‖scale*B‖ * (C₀ / Real.log K +
          (C₁+(1+C₀+C₁)*C₂)*(Real.log L)^N / Real.sqrt L) * Cw := by
  classical
  obtain ⟨C₀,C₁,C₂,Cw,N,hC₀,hC₁,hC₂,hCw,hbox⟩ :=
    integerPrimorialDivisorSeries_box_integral_uniform m A hA μ W
  refine ⟨C₀,C₁,C₂,Cw,N,hC₀,hC₁,hC₂,hCw,?_⟩
  filter_upwards [hbox, eventually_ge_atTop (max 1 (Real.exp 1))] with L hboxL hlarge
  intro h D K hD hDexp hshift hbound hK hlogK hKL hscale
  have hL : 1 ≤ L := le_trans (le_max_left _ _) hlarge
  have hL0 : 0 < L := by linarith
  have hr : 1 ≤ Real.sqrt L := by
    have hh := Real.sq_sqrt hL0.le
    have hp := Real.sqrt_nonneg L
    nlinarith
  have hz : 1 ≤ (Real.log L)^N := by
    apply one_le_pow₀
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hlarge)
  let B : ℂ := ((primorial K : ℂ) / (Nat.totient (primorial K) : ℂ)) ^ (shiftValues h).card
  let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
  have hb : 1 ≤ ‖B‖ := primorial_totient_ratio_norm_ge_one K (shiftValues h).card
  have he : 0 ≤ C₀/Real.log K := by positivity
  have hh : 0 ≤ C₁*(Real.log L)^N/Real.sqrt L := by
    have : 0 ≤ Real.log L := Real.log_nonneg hL
    positivity
  have hv : 0 ≤ C₂/Real.sqrt L := by positivity
  have habs := primorial_box_error_absorb ‖B‖ (C₀/Real.log K)
    (C₁*(Real.log L)^N/Real.sqrt L) (C₂/Real.sqrt L)
    C₀ C₁ C₂ ((Real.log L)^N) (Real.sqrt L) (Real.log K)
    hb he hh hv hC₀ hC₁ hC₂ hz hr hlogK le_rfl le_rfl le_rfl
  have hbnd := hboxL h D K hD hDexp hshift hbound hK hKL hscale
  apply hbnd.trans
  have hn := mul_le_mul_of_nonneg_left habs (norm_nonneg scale)
  have hn' := mul_le_mul_of_nonneg_right hn hCw
  rw [norm_mul]
  convert hn' using 1 <;> ring

#print axioms integerPrimorialDivisorSeries_box_relative
end GoldbachEvenClasses
