module
public import CorrelationBoxIntegral
public import CorrelationKernelUniform
public import SingularSeriesBound
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap

/-- Uniform retained-box integral error, with all shift dependence removed
from the coefficient except the explicit scale. -/
theorem divisorFourierSeries_box_integral_uniform (m : ℕ)
    (μ : Measure (Fin m → ℝ)) [Measure.HasTemperateGrowth μ]
    (W : 𝓢((Fin m → ℝ), ℂ)) :
    ∃ C Kζ A Cs : ℝ, ∃ N Ns : ℕ,
      0 ≤ C ∧ 0 ≤ Kζ ∧ 0 ≤ A ∧ 0 ≤ Cs ∧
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
        (‖scale‖ * (H+(Cs*(Real.log L)^Ns+H)*V)) * A := by
  classical
  obtain ⟨C, Kζ, N, hC, hK, hbox⟩ := divisorFourierSeries_box_integral_error m μ W
  obtain ⟨A, hA, hkernel⟩ := repeatedCoordinateKernel_uniform_integral_bound μ W
  obtain ⟨Cs, Ns, hCs, hseries⟩ := singularSeries_polylog m
  refine ⟨C, Kζ, A, Cs, N, Ns, hC, hK, hA, hCs, ?_⟩
  filter_upwards [hbox, hseries, eventually_ge_atTop (1:ℝ)] with L hboxL hseriesL hL
  intro h D hD hDexp hshift hbound
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hV : 0 ≤ Kζ / Real.sqrt L := by positivity
  have hH : 0 ≤ C * Real.log L ^ N / Real.sqrt L := by positivity
  have hb := hboxL h D hD hDexp hshift hbound
  have hs := hseriesL h D hD hDexp hshift hbound
  have hk := hkernel h
  apply hb.trans
  have hcoeff : 0 ≤ ‖(L:ℂ)^(-((shiftValues h).card:ℤ))‖ *
      (C * Real.log L ^ N / Real.sqrt L +
      (‖∏' p : ℕ, singularPrimeFactor m h p‖ + C * Real.log L ^ N / Real.sqrt L) *
       (Kζ / Real.sqrt L)) := by positivity
  have hk0 : 0 ≤ ∫ y, ‖W y * repeatedCoordinateKernel h y‖ ∂μ :=
    integral_nonneg (fun _ => norm_nonneg _)
  have hc : C * Real.log L ^ N / Real.sqrt L +
      (‖∏' p : ℕ, singularPrimeFactor m h p‖ + C * Real.log L ^ N / Real.sqrt L) * (Kζ / Real.sqrt L) ≤
      C * Real.log L ^ N / Real.sqrt L +
      (Cs * Real.log L ^ Ns + C * Real.log L ^ N / Real.sqrt L) * (Kζ / Real.sqrt L) := by
    gcongr
  exact mul_le_mul (mul_le_mul_of_nonneg_left hc (norm_nonneg _)) hk hk0 (by positivity)


#print axioms divisorFourierSeries_box_integral_uniform
end PrimeShifts
