module
public import CorrelationFourierBox
public import CorrelationKernelGrowth
@[expose] public section

namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap

/-- Integrating the retained-box divisor-series estimate incurs the stated
uniform Euler/zeta error times an integrable Schwartz-kernel norm. This is
before evaluating the kernel integral by Fourier inversion. -/
theorem divisorFourierSeries_box_integral_error (m : ℕ)
    (μ : Measure (Fin m → ℝ)) [Measure.HasTemperateGrowth μ]
    (W : 𝓢((Fin m → ℝ), ℂ)) :
    ∃ C Kζ : ℝ, ∃ N : ℕ, 0 ≤ C ∧ 0 ≤ Kζ ∧
      ∀ᶠ L : ℝ in atTop,
      ∀ (h : Fin m → ℤ) (D : ℤ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L →
      (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      let H : ℝ := C*(Real.log L)^N / Real.sqrt L
      let V : ℝ := Kζ / Real.sqrt L
      let S : ℂ := ∏' p : ℕ, singularPrimeFactor m h p
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      ‖∫ y, (if ∀ i, |y i| ≤ Real.sqrt L then
        W y * ((∑' d : Fin m → ℕ, divisorFourierTerm h
          (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) d) -
          scale*S*repeatedCoordinateKernel h y) else 0) ∂μ‖ ≤
        (‖scale‖ * (H+(‖S‖+H)*V)) *
          ∫ y, ‖W y * repeatedCoordinateKernel h y‖ ∂μ := by
  classical
  obtain ⟨C, Kζ, N, hC, hKζ, hbox⟩ := divisorFourierSeries_fourierBox m
  refine ⟨C, Kζ, N, hC, hKζ, ?_⟩
  filter_upwards [hbox, eventually_ge_atTop (1:ℝ)] with L hboxL hL
  intro h D hD hDexp hshift hDshift
  let H : ℝ := C*(Real.log L)^N / Real.sqrt L
  let V : ℝ := Kζ / Real.sqrt L
  let S : ℂ := ∏' p : ℕ, singularPrimeFactor m h p
  let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
  let B : ℝ := ‖scale‖ * (H+(‖S‖+H)*V)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hweight : Integrable (fun y => B * ‖W y * repeatedCoordinateKernel h y‖) μ :=
    ((repeatedCoordinateKernel_schwartz_integrable μ W h).norm).const_mul B
  apply (norm_integral_le_of_norm_le hweight ?_).trans
  swap
  · filter_upwards with y
    by_cases hy : ∀ i, |y i| ≤ Real.sqrt L
    · rw [if_pos hy]
      obtain ⟨eH, eV, heq, heH, heV⟩ := hboxL h y D hD hDexp hshift hDshift hy
      let Q : ℂ := ∑' d : Fin m → ℕ, divisorFourierTerm h
        (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) d
      let K : ℂ := repeatedCoordinateKernel h y
      have heq' : Q = (S+eH) * ((scale*K)*(1+eV)) := by
        simpa [Q, S, scale, K, repeatedCoordinateKernel] using heq
      have hid : Q-scale*S*K = scale*K*(eH+(S+eH)*eV) := by rw [heq']; ring
      have hcoeff : ‖eH+(S+eH)*eV‖ ≤ H+(‖S‖+H)*V := by
        have h1 : ‖S+eH‖ ≤ ‖S‖+H := by
          have hsum := norm_add_le S eH
          dsimp [H] at *
          linarith
        have h2 : ‖(S+eH)*eV‖ ≤ (‖S‖+H)*V := by
          rw [norm_mul]
          exact mul_le_mul h1 heV (norm_nonneg _) (by positivity)
        exact (norm_add_le eH ((S+eH)*eV)).trans (add_le_add heH h2)
      change ‖W y * (Q-scale*S*K)‖ ≤ B * ‖W y*K‖
      rw [hid]
      simp only [norm_mul]
      dsimp [B]
      have hh := mul_le_mul_of_nonneg_left hcoeff (mul_nonneg (norm_nonneg (W y))
        (mul_nonneg (norm_nonneg scale) (norm_nonneg K)))
      nlinarith
    · simp only [hy, ↓reduceIte, norm_zero]
      exact mul_nonneg hB (norm_nonneg _)
  · rw [integral_const_mul]

#print axioms divisorFourierSeries_box_integral_error
end PrimeShifts
