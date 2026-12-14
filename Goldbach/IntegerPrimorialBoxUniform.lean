module
public import Goldbach.IntegerPrimorialBoxIntegral
public import CorrelationKernelUniform
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory PrimeShifts
open scoped Topology SchwartzMap

/-- Primorial retained-box bound with a kernel constant uniform in the shifts. -/
theorem integerPrimorialDivisorSeries_box_integral_uniform (m : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (μ : Measure (Fin m → ℝ)) [Measure.HasTemperateGrowth μ]
    (W : 𝓢((Fin m → ℝ), ℂ)) :
    ∃ C₀ C₁ C₂ Cw : ℝ, ∃ N : ℕ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ Cw ∧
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
          Cw := by
  classical
  obtain ⟨C₀,C₁,C₂,N,hC₀,hC₁,hC₂,hbox⟩ := integerPrimorialDivisorSeries_box_integral_error m A hA μ W
  obtain ⟨Cw,hCw,hkernel⟩ := repeatedCoordinateKernel_uniform_integral_bound μ W
  refine ⟨C₀,C₁,C₂,Cw,N,hC₀,hC₁,hC₂,hCw,?_⟩
  filter_upwards [hbox, eventually_ge_atTop (1:ℝ)] with L hboxL hL
  intro h D K hD hDexp hshift hDshift hK hKL hscale
  have hk : (1:ℝ) < K := by exact_mod_cast (show 1 < K by omega)
  have hlogK : 0 < Real.log K := Real.log_pos hk
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hb := hboxL h D K hD hDexp hshift hDshift hK hKL hscale
  apply hb.trans
  apply mul_le_mul_of_nonneg_left (hkernel h)
  positivity

#print axioms integerPrimorialDivisorSeries_box_integral_uniform
end GoldbachEvenClasses
