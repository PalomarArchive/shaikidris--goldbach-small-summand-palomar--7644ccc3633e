module
public import CorrelationErrorAbsorb
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- Manuscript-scale error for the ordinary divisor-density sum. -/
theorem compact_test_density_asymptotic {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F) :
    ∃ W : 𝓢((Fin m → ℝ), ℂ), ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin m → ℤ) (D : ℤ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      let S : ℂ := ∏' p : ℕ, singularPrimeFactor m h p
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      ‖(∑' d : Fin m → ℕ,
        ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (primeTupleDensity h d : ℂ)) *
          F (WithLp.toLp 2 (fun i => Real.log (d i) / L))) -
        (scale*S) * ∫ y, W y * repeatedCoordinateKernel h y‖ ≤
        C * (Real.log L)^N * (‖scale‖ / Real.sqrt L) := by
  classical
  let M : ℕ := m+2
  obtain ⟨W,C,K,A,Cs,Ct,Ck,N,Ns,hC,hK,hA,hCs,hCt,hCk,herr⟩ :=
    compact_test_density_error_bound F hcompact hsmooth M
  obtain ⟨Cs', Ns', hCs', hseries⟩ := singularSeries_polylog m
  let T : ℝ := Ct^(2^(m+1) : ℕ) *
    ∫ y, ‖y‖^(2*((2^(m+1) : ℕ)+M)) * ‖W y‖
  let U : ℝ := Ck * ∫ y, ‖y‖^(2*M) * ‖W y‖ + ‖y‖^(2*M+2^m) * ‖W y‖
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  let Cmax := Cs+Cs'
  let Cnew := A*(C+(Cmax+C)*K)+T+Cmax*U
  refine ⟨W,Cnew,N+Ns+Ns',?_,?_⟩
  · dsimp [Cnew,Cmax]; positivity
  filter_upwards [herr,hseries,eventually_ge_atTop (max 1 (Real.exp 1))] with L herrL hseriesL hlarge
  intro h D hD hDexp hshift hbound
  have hL : 1 ≤ L := le_trans (le_max_left _ _) hlarge
  have hL0 : 0 < L := by linarith
  have hr : 1 ≤ Real.sqrt L := by
    have hh := Real.sq_sqrt hL0.le
    have hp := Real.sqrt_nonneg L
    nlinarith
  have hz : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hlarge)
  let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
  let S : ℂ := ∏' p : ℕ, singularPrimeFactor m h p
  have hs := hseriesL h D hD hDexp hshift hbound
  change ‖S‖ ≤ Cs' * (Real.log L)^Ns' at hs
  have hu : 1/L^M ≤ ‖scale‖ / Real.sqrt L := inverse_power_tail_le_shift_scale h L hL
  have hv : 1/(Real.sqrt L)^(2*M) ≤ 1/Real.sqrt L := by
    have hsq : (Real.sqrt L)^(2*M) = L^M := by rw [pow_mul, Real.sq_sqrt hL0.le]
    rw [hsq]
    have hh : Real.sqrt L ≤ L^M := by
      have hpow : L ≤ L^M := by
        have : 1 ≤ M := by dsimp [M]; omega
        simpa using pow_le_pow_right₀ hL this
      have hsqrt : Real.sqrt L ≤ L := by
        have hp := Real.sqrt_nonneg L
        have hh := Real.sq_sqrt hL0.le
        nlinarith
      exact hsqrt.trans hpow
    exact one_div_le_one_div_of_le (Real.sqrt_pos.2 hL0) hh
  have hb := herrL h D hD hDexp hshift hbound
  have hp1 : (Real.log L)^Ns ≤ (Real.log L)^(Ns+Ns') :=
    pow_le_pow_right₀ hz (Nat.le_add_right Ns Ns')
  have hp2 : (Real.log L)^Ns' ≤ (Real.log L)^(Ns+Ns') :=
    pow_le_pow_right₀ hz (Nat.le_add_left Ns' Ns)
  have hcoeff : Cs * (Real.log L)^Ns ≤ Cmax * (Real.log L)^(Ns+Ns') := by
    dsimp [Cmax]
    have hp := mul_le_mul_of_nonneg_left hp1 hCs
    nlinarith [mul_nonneg hCs' (show 0 ≤ (Real.log L)^(Ns+Ns') by positivity)]
  have hs' : ‖S‖ ≤ Cmax * (Real.log L)^(Ns+Ns') := by
    apply hs.trans
    dsimp [Cmax]
    have hp := mul_le_mul_of_nonneg_left hp2 hCs'
    nlinarith [mul_nonneg hCs (show 0 ≤ (Real.log L)^(Ns+Ns') by positivity)]
  have hwide :
      (‖scale‖ * (C*(Real.log L)^N / Real.sqrt L +
        (Cs*(Real.log L)^Ns+C*(Real.log L)^N/Real.sqrt L)*(K/Real.sqrt L)))*A +
        T*(1/L^M) + (‖scale‖*‖S‖)*(U*(1/(Real.sqrt L)^(2*M))) ≤
      (‖scale‖ * (C*(Real.log L)^N / Real.sqrt L +
        (Cmax*(Real.log L)^(Ns+Ns')+C*(Real.log L)^N/Real.sqrt L)*(K/Real.sqrt L)))*A +
        T*(1/L^M) + (‖scale‖*(Cmax*(Real.log L)^(Ns+Ns')))*(U*(1/(Real.sqrt L)^(2*M))) := by
    gcongr
  have habs := absorb_fourier_errors C K A Cmax T U ‖scale‖ (Real.log L) (Real.sqrt L)
    (1/L^M) (1/(Real.sqrt L)^(2*M)) N (Ns+Ns') hC hK hA (by dsimp [Cmax]; positivity) hT hU
    (norm_nonneg _) hz hr (by positivity) hu hv
  have heqbound :
      (‖scale‖ * (C*(Real.log L)^N / Real.sqrt L +
        (Cs*(Real.log L)^Ns+C*(Real.log L)^N/Real.sqrt L)*(K/Real.sqrt L)))*A +
        (Ct^(2^(m+1) : ℕ) * ∫ y, ‖y‖^(2*((2^(m+1) : ℕ)+M)) * ‖W y‖) / L^M +
        ‖scale*S‖ * ((Ck/(Real.sqrt L)^(2*M)) *
          ∫ y, ‖y‖^(2*M)*‖W y‖ + ‖y‖^(2*M+2^m)*‖W y‖) =
      (‖scale‖ * (C*(Real.log L)^N / Real.sqrt L +
        (Cs*(Real.log L)^Ns+C*(Real.log L)^N/Real.sqrt L)*(K/Real.sqrt L)))*A +
        T*(1/L^M) + (‖scale‖*‖S‖)*(U*(1/(Real.sqrt L)^(2*M))) := by
    rw [norm_mul]
    dsimp [T,U]
    ring
  change _ ≤ (‖scale‖ * (C*(Real.log L)^N / Real.sqrt L +
        (Cs*(Real.log L)^Ns+C*(Real.log L)^N/Real.sqrt L)*(K/Real.sqrt L)))*A +
        (Ct^(2^(m+1) : ℕ) * ∫ y, ‖y‖^(2*((2^(m+1) : ℕ)+M)) * ‖W y‖) / L^M +
        ‖scale*S‖ * ((Ck/(Real.sqrt L)^(2*M)) *
          ∫ y, ‖y‖^(2*M)*‖W y‖ + ‖y‖^(2*M+2^m)*‖W y‖) at hb
  rw [heqbound] at hb
  have heq := hb.trans (hwide.trans habs)
  simpa only [Nat.add_assoc, Cnew] using heq

#print axioms compact_test_density_asymptotic
end PrimeShifts
