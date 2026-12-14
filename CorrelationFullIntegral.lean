module
public import CorrelationIntegralSplit
public import CorrelationSeriesIntegrable
public import CorrelationBoxUniform
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory
open scoped SchwartzMap

/-- Concrete box-and-tail decomposition for the actual Fourier series. -/
theorem divisorFourierSeries_full_error_split {m : ℕ}
    (μ : Measure (Fin m → ℝ)) [Measure.HasTemperateGrowth μ]
    (W : 𝓢((Fin m → ℝ), ℂ)) (h : Fin m → ℤ) (L : ℝ) (hL : 0 < L) :
    let Q := fun y : Fin m → ℝ => ∑' d : Fin m → ℕ, divisorFourierTerm h
      (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) d
    let a : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ)) * ∏' p : ℕ, singularPrimeFactor m h p
    ‖(∫ y, W y * Q y ∂μ) - a * ∫ y, W y * repeatedCoordinateKernel h y ∂μ‖ ≤
      ‖∫ y, (if ∀ i, |y i| ≤ Real.sqrt L then
          W y * (Q y - a*repeatedCoordinateKernel h y) else 0) ∂μ‖ +
      ‖∫ y, (if ∃ i, Real.sqrt L < |y i| then W y * Q y else 0) ∂μ‖ +
      ‖a‖ * ‖∫ y, (if ∃ i, Real.sqrt L < |y i| then
          W y * repeatedCoordinateKernel h y else 0) ∂μ‖ := by
  classical
  let Q := fun y : Fin m → ℝ => ∑' d : Fin m → ℕ, divisorFourierTerm h
    (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) d
  let a : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ)) * ∏' p : ℕ, singularPrimeFactor m h p
  let s : Set (Fin m → ℝ) := {y | ∀ i, |y i| ≤ Real.sqrt L}
  have hs : MeasurableSet s := by
    dsimp [s]
    simpa only [Set.setOf_forall] using
      (MeasurableSet.iInter (fun i : Fin m => measurableSet_le
        (((continuous_apply i : Continuous (fun y : Fin m → ℝ => y i)).abs).measurable)
        (measurable_const : Measurable (fun _ : Fin m → ℝ => Real.sqrt L))))
  let F := fun y => W y * Q y
  let G := fun y => a * (W y * repeatedCoordinateKernel h y)
  have hF : Integrable F μ := divisorFourierSeries_integrable μ W h L hL
  have hG : Integrable G μ := (repeatedCoordinateKernel_schwartz_integrable μ W h).const_mul a
  have ht := norm_integral_sub_le_box_and_tails μ s hs F G hF hG
  have hmain : ∫ y, G y ∂μ = a * ∫ y, W y * repeatedCoordinateKernel h y ∂μ := by
    dsimp [G]
    rw [integral_const_mul]
  have hbox : (fun y => s.indicator (fun y => F y - G y) y) =
      (fun y => if ∀ i, |y i| ≤ Real.sqrt L then
        W y * (Q y - a * repeatedCoordinateKernel h y) else 0) := by
    funext y
    by_cases hy : ∀ i, |y i| ≤ Real.sqrt L
    · simp only [s, Set.indicator_apply, Set.mem_setOf_eq, hy, ite_true, F, G]
      ring
    · simp [s, Set.indicator, hy]
  have htail : (fun y => sᶜ.indicator F y) =
      (fun y => if ∃ i, Real.sqrt L < |y i| then W y * Q y else 0) := by
    funext y
    by_cases hy : ∀ i, |y i| ≤ Real.sqrt L
    · simp [s, Set.indicator, F, hy, not_exists, not_lt]
    · have hy' : ∃ i, Real.sqrt L < |y i| := by simpa [not_forall, not_le] using hy
      simp [s, Set.indicator, F, hy, hy']
  have htailG : (fun y => sᶜ.indicator G y) =
      (fun y => a * (if ∃ i, Real.sqrt L < |y i| then W y * repeatedCoordinateKernel h y else 0)) := by
    funext y
    by_cases hy : ∀ i, |y i| ≤ Real.sqrt L
    · simp [s, Set.indicator, G, hy, not_exists, not_lt]
    · have hy' : ∃ i, Real.sqrt L < |y i| := by simpa [not_forall, not_le] using hy
      simp [s, Set.indicator, G, hy, hy']
  rw [hmain, hbox, htail, htailG, integral_const_mul, norm_mul] at ht
  exact ht

/-- Full ordinary Fourier error bounded by the retained box and both
tail estimates, uniformly in the shifts. -/
theorem divisorFourierSeries_full_error_bound (m M : ℕ)
    (μ : Measure (Fin m → ℝ)) [Measure.HasTemperateGrowth μ]
    (W : 𝓢((Fin m → ℝ), ℂ)) :
    ∃ C Kζ A Cs Ct Ck : ℝ, ∃ N Ns : ℕ,
      0 ≤ C ∧ 0 ≤ Kζ ∧ 0 ≤ A ∧ 0 ≤ Cs ∧ 1 ≤ Ct ∧ 0 ≤ Ck ∧
      ∀ᶠ L : ℝ in Filter.atTop, ∀ (h : Fin m → ℤ) (D : ℤ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      let H : ℝ := C*(Real.log L)^N / Real.sqrt L
      let V : ℝ := Kζ / Real.sqrt L
      let S : ℂ := ∏' p : ℕ, singularPrimeFactor m h p
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      ‖(∫ y, W y * (∑' d : Fin m → ℕ, divisorFourierTerm h
        (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) d) ∂μ) -
        (scale*S) * ∫ y, W y * repeatedCoordinateKernel h y ∂μ‖ ≤
        (‖scale‖ * (H+(Cs*(Real.log L)^Ns+H)*V)) * A +
        (Ct^(2^(m+1) : ℕ) *
          ∫ y, ‖y‖^(2*((2^(m+1) : ℕ)+M)) * ‖W y‖ ∂μ) / L^M +
        ‖scale*S‖ * ((Ck/(Real.sqrt L)^(2*M)) *
          ∫ y, ‖y‖^(2*M) * ‖W y‖ + ‖y‖^(2*M+2^m) * ‖W y‖ ∂μ) := by
  classical
  obtain ⟨C,Kζ,A,Cs,N,Ns,hC,hK,hA,hCs,hbox⟩ := divisorFourierSeries_box_integral_uniform m μ W
  obtain ⟨Ct,hCt,htail⟩ := divisorFourierSeries_box_tail m M μ W
  obtain ⟨Ck,hCk,hkernel⟩ := repeatedCoordinateKernel_box_tail μ W (2*M)
  refine ⟨C,Kζ,A,Cs,Ct,Ck,N,Ns,hC,hK,hA,hCs,hCt,hCk,?_⟩
  filter_upwards [hbox,htail,Filter.eventually_gt_atTop (0:ℝ)] with L hboxL htailL hL
  intro h D hD hDexp hshift hbound
  have hsplit := divisorFourierSeries_full_error_split μ W h L hL
  have hb := hboxL h D hD hDexp hshift hbound
  have ht := htailL h
  have hk := hkernel h (Real.sqrt L) (Real.sqrt_pos.2 hL)
  exact hsplit.trans (add_le_add (add_le_add hb ht) (mul_le_mul_of_nonneg_left hk (norm_nonneg _)))

#print axioms divisorFourierSeries_full_error_bound

#print axioms divisorFourierSeries_full_error_split
end PrimeShifts
