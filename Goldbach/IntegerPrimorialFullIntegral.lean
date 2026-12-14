module
public import CorrelationIntegralSplit
public import Goldbach.IntegerSeriesIntegrable
public import Goldbach.IntegerPrimorialBoxUniform
public import Goldbach.IntegerPrimorialBoxTail
public import Goldbach.IntegerPrimorialDensity
public import CorrelationKernelTail
@[expose] public section
namespace GoldbachEvenClasses
open Finset MeasureTheory PrimeShifts
open scoped SchwartzMap

/-- Concrete box-and-tail decomposition for the actual Fourier series. -/
theorem integerPrimorialDivisorSeries_full_error_split {m : ℕ}
    (μ : Measure (Fin m → ℝ)) [Measure.HasTemperateGrowth μ]
    (W : 𝓢((Fin m → ℝ), ℂ)) (h : Fin m → ℤ) (P : Finset ℕ) (a : ℂ) (L : ℝ) (hL : 0 < L) :
    let Q := fun y : Fin m → ℝ => ∑' d : Fin m → ℕ, integerPrimorialDivisorFourierTerm h
      (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) P d
    ‖(∫ y, W y * Q y ∂μ) - a * ∫ y, W y * repeatedCoordinateKernel h y ∂μ‖ ≤
      ‖∫ y, (if ∀ i, |y i| ≤ Real.sqrt L then
          W y * (Q y - a*repeatedCoordinateKernel h y) else 0) ∂μ‖ +
      ‖∫ y, (if ∃ i, Real.sqrt L < |y i| then W y * Q y else 0) ∂μ‖ +
      ‖a‖ * ‖∫ y, (if ∃ i, Real.sqrt L < |y i| then
          W y * repeatedCoordinateKernel h y else 0) ∂μ‖ := by
  classical
  let Q := fun y : Fin m → ℝ => ∑' d : Fin m → ℕ, integerPrimorialDivisorFourierTerm h
    (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) P d
  let s : Set (Fin m → ℝ) := {y | ∀ i, |y i| ≤ Real.sqrt L}
  have hs : MeasurableSet s := by
    dsimp [s]
    simpa only [Set.setOf_forall] using
      (MeasurableSet.iInter (fun i : Fin m => measurableSet_le
        (((continuous_apply i : Continuous (fun y : Fin m → ℝ => y i)).abs).measurable)
        (measurable_const : Measurable (fun _ : Fin m → ℝ => Real.sqrt L))))
  let F := fun y => W y * Q y
  let G := fun y => a * (W y * repeatedCoordinateKernel h y)
  have hF : Integrable F μ := integerPrimorialDivisorSeries_integrable μ W h P L hL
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


/-- Full restricted-series error with explicit retained-box and tail costs. -/
theorem integerPrimorialDivisorSeries_full_error_bound (m M : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (μ : Measure (Fin m → ℝ)) [Measure.HasTemperateGrowth μ]
    (W : 𝓢((Fin m → ℝ), ℂ)) :
    ∃ C₀ C₁ C₂ Cw Ct Ck : ℝ, ∃ N : ℕ,
      0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ Cw ∧ 1 ≤ Ct ∧ 0 ≤ Ck ∧
      ∀ᶠ L : ℝ in Filter.atTop, ∀ (h : Fin m → ℤ) (D : ℤ) (K : ℕ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      3 ≤ K → K ≤ ⌈L⌉₊ → Real.log (2*(D:ℝ)) ≤ A*K →
      let E : ℝ := C₀ / Real.log K
      let H : ℝ := C₁ * (Real.log L)^N / Real.sqrt L
      let V : ℝ := C₂ / Real.sqrt L
      let B : ℂ := ((primorial K : ℂ) / (Nat.totient (primorial K) : ℂ)) ^ (shiftValues h).card
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      ‖(∫ y, W y * (∑' d : Fin m → ℕ, integerPrimorialDivisorFourierTerm h
        (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) (primeCutoff K) d) ∂μ) -
        (scale*B) * ∫ y, W y * repeatedCoordinateKernel h y ∂μ‖ ≤
        (‖scale‖ * (‖B‖*E+H+(‖B‖*(1+E)+H)*V)) * Cw +
        (Ct^(2^(m+1) : ℕ) *
          ∫ y, ‖y‖^(2*((2^(m+1) : ℕ)+M)) * ‖W y‖ ∂μ) / L^M +
        ‖scale*B‖ * ((Ck/(Real.sqrt L)^(2*M)) *
          ∫ y, ‖y‖^(2*M) * ‖W y‖ + ‖y‖^(2*M+2^m) * ‖W y‖ ∂μ) := by
  classical
  obtain ⟨C₀,C₁,C₂,Cw,N,hC₀,hC₁,hC₂,hCw,hbox⟩ :=
    integerPrimorialDivisorSeries_box_integral_uniform m A hA μ W
  obtain ⟨Ct,hCt,htail⟩ := integerPrimorialDivisorSeries_box_tail m M μ W
  obtain ⟨Ck,hCk,hkernel⟩ := repeatedCoordinateKernel_box_tail μ W (2*M)
  refine ⟨C₀,C₁,C₂,Cw,Ct,Ck,N,hC₀,hC₁,hC₂,hCw,hCt,hCk,?_⟩
  filter_upwards [hbox,htail,Filter.eventually_gt_atTop (0:ℝ)] with L hboxL htailL hL
  intro h D K hD hDexp hshift hbound hK hKL hscale
  let B : ℂ := ((primorial K : ℂ) / (Nat.totient (primorial K) : ℂ)) ^ (shiftValues h).card
  let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
  have hsplit := integerPrimorialDivisorSeries_full_error_split μ W h (primeCutoff K) (scale*B) L hL
  have hb := hboxL h D K hD hDexp hshift hbound hK hKL hscale
  simp_rw [← integerPrimorialDivisorFourierTerm_eq_coprime] at hb
  have ht := htailL h (primeCutoff K)
  have hk := hkernel h (Real.sqrt L) (Real.sqrt_pos.2 hL)
  exact hsplit.trans (add_le_add (add_le_add hb ht) (mul_le_mul_of_nonneg_left hk (norm_nonneg _)))

#print axioms integerPrimorialDivisorSeries_full_error_bound

#print axioms integerPrimorialDivisorSeries_full_error_split
end GoldbachEvenClasses
