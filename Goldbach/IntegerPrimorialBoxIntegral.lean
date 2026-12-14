module
public import Goldbach.IntegerDivisorFourierBox
public import CorrelationKernelGrowth
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory PrimeShifts
open scoped Topology SchwartzMap

/-- Integrated retained-box error for the coprime divisor series. -/
theorem integerPrimorialDivisorSeries_box_integral_error (m : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (μ : Measure (Fin m → ℝ)) [Measure.HasTemperateGrowth μ]
    (W : 𝓢((Fin m → ℝ), ℂ)) :
    ∃ C₀ C₁ C₂ : ℝ, ∃ N : ℕ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin m → ℤ) (D : ℤ) (K : ℕ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L →
      (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) → 3 ≤ K → K ≤ ⌈L⌉₊ →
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
        (‖scale‖ * (‖B‖*E+H+(‖B‖*(1+E)+H)*V)) *
          ∫ y, ‖W y * repeatedCoordinateKernel h y‖ ∂μ := by
  classical
  obtain ⟨C₀,C₁,C₂,N,hC₀,hC₁,hC₂,hbox⟩ := integerPrimorialDivisorSeries_fourierBox m A hA
  refine ⟨C₀,C₁,C₂,N,hC₀,hC₁,hC₂,?_⟩
  filter_upwards [hbox, eventually_ge_atTop (1:ℝ)] with L hboxL hL
  intro h D K hD hDexp hshift hDshift hK hKL hscale
  let E : ℝ := C₀ / Real.log K
  let H : ℝ := C₁ * (Real.log L)^N / Real.sqrt L
  let V : ℝ := C₂ / Real.sqrt L
  let B : ℂ := ((primorial K : ℂ) / (Nat.totient (primorial K) : ℂ)) ^ (shiftValues h).card
  let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
  let R : ℝ := ‖scale‖ * (‖B‖*E+H+(‖B‖*(1+E)+H)*V)
  have hk : (1:ℝ) < K := by exact_mod_cast (show 1 < K by omega)
  have hlogK : 0 < Real.log K := Real.log_pos hk
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hweight : Integrable (fun y => R * ‖W y * repeatedCoordinateKernel h y‖) μ :=
    ((repeatedCoordinateKernel_schwartz_integrable μ W h).norm).const_mul R
  apply (norm_integral_le_of_norm_le hweight ?_).trans
  swap
  · filter_upwards with y
    by_cases hy : ∀ i, |y i| ≤ Real.sqrt L
    · rw [if_pos hy]
      obtain ⟨e₀,eH,eV,he₀,heH,heV,heq⟩ := hboxL h y D K hD hDexp hshift hDshift hy hK hKL hscale
      let Q : ℂ := ∑' d : Fin m → ℕ, if ∀ i, (d i).Coprime (primorial K) then
        integerDivisorFourierTerm h (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) d else 0
      let T : ℂ := repeatedCoordinateKernel h y
      have heq' : Q = (B*(1+e₀)+eH)*((scale*T)*(1+eV)) := by
        simpa [Q,B,scale,T,repeatedCoordinateKernel] using heq
      have hid : Q-scale*B*T = scale*T*(B*e₀+eH+(B*(1+e₀)+eH)*eV) := by rw [heq']; ring
      have hc : ‖B*e₀+eH+(B*(1+e₀)+eH)*eV‖ ≤
          ‖B‖*E+H+(‖B‖*(1+E)+H)*V := by
        have hB0 : ‖B*e₀‖ ≤ ‖B‖*E := by rw [norm_mul]; exact mul_le_mul_of_nonneg_left he₀ (norm_nonneg _)
        have h1 : ‖1+e₀‖ ≤ 1+E := by
          have ht := norm_add_le (1:ℂ) e₀
          simp only [norm_one] at ht
          linarith
        have hB1 : ‖B*(1+e₀)+eH‖ ≤ ‖B‖*(1+E)+H := by
          have ht := norm_add_le (B*(1+e₀)) eH
          rw [norm_mul] at ht
          nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg B)]
        have hv : ‖(B*(1+e₀)+eH)*eV‖ ≤ (‖B‖*(1+E)+H)*V := by
          rw [norm_mul]
          exact mul_le_mul hB1 heV (norm_nonneg _) (by positivity)
        exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hB0 heH)) hv)
      change ‖W y * (Q-scale*B*T)‖ ≤ R * ‖W y*T‖
      rw [hid]
      simp only [norm_mul]
      dsimp [R]
      have hh := mul_le_mul_of_nonneg_left hc (mul_nonneg (norm_nonneg (W y))
        (mul_nonneg (norm_nonneg scale) (norm_nonneg T)))
      nlinarith
    · simp only [hy, ↓reduceIte, norm_zero]
      exact mul_nonneg hR (norm_nonneg _)
  · rw [integral_const_mul]

#print axioms integerPrimorialDivisorSeries_box_integral_error
end GoldbachEvenClasses
