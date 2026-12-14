module
public import CorrelationPrimeTransfer
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- The exact damped representation used in the divisor correlation. -/
def CorrelationDampedRep {m : ℕ} (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (W : 𝓢((Fin m → ℝ), ℂ)) : Prop :=
  ∀ x : Fin m → ℝ, F (WithLp.toLp 2 x) = ∫ y : Fin m → ℝ,
    Complex.exp ((-(∑ i, (x i : ℂ))) -
      ((inner ℝ (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin m))
        (WithLp.toLp 2 x) : ℝ) : ℂ) * Complex.I) * W y

theorem compact_test_divisor_fourier_given {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (W : 𝓢((Fin m → ℝ), ℂ)) (hrep : CorrelationDampedRep F W) :
    ∀ (d : Fin m → ℕ) (L : ℝ),
      (∀ i, 0 < d i) → L ≠ 0 →
      F (WithLp.toLp 2 (fun i => Real.log (d i) / L)) =
        ∫ y : Fin m → ℝ,
          (∏ i, (d i : ℂ) ^ (-((1+Complex.I*(y i:ℂ))/(L:ℂ)))) * W y := by
  intro d L hd hL
  rw [hrep]
  apply integral_congr_ae
  filter_upwards with y
  rw [divisor_frequency_phase d L hd hL y]


theorem compact_test_density_fourier_given {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (W : 𝓢((Fin m → ℝ), ℂ)) (hrep : CorrelationDampedRep F W) :
    ∀ (h : Fin m → ℤ) (L : ℝ), 0 < L →
      (∑' d : Fin m → ℕ,
        ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (primeTupleDensity h d : ℂ)) *
          F (WithLp.toLp 2 (fun i => Real.log (d i) / L))) =
      ∫ y : Fin m → ℝ, W y * (∑' d : Fin m → ℕ, divisorFourierTerm h
        (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) d) := by
  classical
  have hW := compact_test_divisor_fourier_given F W hrep
  intro h L hL
  rw [← divisorFourierSeries_integral_exchange volume W h L hL]
  apply tsum_congr
  intro d
  by_cases hd : ∀ i, 0 < d i
  · rw [hW d L hd (ne_of_gt hL), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    unfold divisorFourierTerm
    rw [Finset.prod_mul_distrib]
    ring
  · have hz : ∃ i, d i = 0 := by
      push_neg at hd
      obtain ⟨i,hi⟩ := hd
      exact ⟨i, by omega⟩
    obtain ⟨i,hi⟩ := hz
    have hm : (∏ j, ((ArithmeticFunction.moebius (d j) : ℤ) : ℂ)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi]
    rw [hm, zero_mul, zero_mul]
    have hterm (y : Fin m → ℝ) : divisorFourierTerm h
        (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) d = 0 := by
      unfold divisorFourierTerm
      rw [Finset.prod_mul_distrib, hm]
      simp
    simp [hterm]


theorem compact_test_density_error_bound_given {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (W : 𝓢((Fin m → ℝ), ℂ)) (hrep : CorrelationDampedRep F W) (M : ℕ) :
    ∃ C Kζ A Cs Ct Ck : ℝ, ∃ N Ns : ℕ,
      0 ≤ C ∧ 0 ≤ Kζ ∧ 0 ≤ A ∧ 0 ≤ Cs ∧ 1 ≤ Ct ∧ 0 ≤ Ck ∧
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin m → ℤ) (D : ℤ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      let H : ℝ := C*(Real.log L)^N / Real.sqrt L
      let V : ℝ := Kζ / Real.sqrt L
      let S : ℂ := ∏' p : ℕ, singularPrimeFactor m h p
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      ‖(∑' d : Fin m → ℕ,
        ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (primeTupleDensity h d : ℂ)) *
          F (WithLp.toLp 2 (fun i => Real.log (d i) / L))) -
        (scale*S) * ∫ y, W y * repeatedCoordinateKernel h y‖ ≤
        (‖scale‖ * (H+(Cs*(Real.log L)^Ns+H)*V)) * A +
        (Ct^(2^(m+1) : ℕ) *
          ∫ y, ‖y‖^(2*((2^(m+1) : ℕ)+M)) * ‖W y‖) / L^M +
        ‖scale*S‖ * ((Ck/(Real.sqrt L)^(2*M)) *
          ∫ y, ‖y‖^(2*M) * ‖W y‖ + ‖y‖^(2*M+2^m) * ‖W y‖) := by
  classical
  have hW := compact_test_density_fourier_given F W hrep
  obtain ⟨C,Kζ,A,Cs,Ct,Ck,N,Ns,hC,hK,hA,hCs,hCt,hCk,herr⟩ :=
    divisorFourierSeries_full_error_bound m M volume W
  refine ⟨C,Kζ,A,Cs,Ct,Ck,N,Ns,hC,hK,hA,hCs,hCt,hCk,?_⟩
  filter_upwards [herr, eventually_gt_atTop (0:ℝ)] with L herrL hL
  intro h D hD hDexp hshift hbound
  rw [hW h L hL]
  exact herrL h D hD hDexp hshift hbound


theorem compact_test_density_asymptotic_given {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (W : 𝓢((Fin m → ℝ), ℂ)) (hrep : CorrelationDampedRep F W) :
    ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧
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
  obtain ⟨C,K,A,Cs,Ct,Ck,N,Ns,hC,hK,hA,hCs,hCt,hCk,herr⟩ :=
    compact_test_density_error_bound_given F W hrep M
  obtain ⟨Cs', Ns', hCs', hseries⟩ := singularSeries_polylog m
  let T : ℝ := Ct^(2^(m+1) : ℕ) *
    ∫ y, ‖y‖^(2*((2^(m+1) : ℕ)+M)) * ‖W y‖
  let U : ℝ := Ck * ∫ y, ‖y‖^(2*M) * ‖W y‖ + ‖y‖^(2*M+2^m) * ‖W y‖
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  let Cmax := Cs+Cs'
  let Cnew := A*(C+(Cmax+C)*K)+T+Cmax*U
  refine ⟨Cnew,N+Ns+Ns',?_,?_⟩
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


theorem simplex_prime_correlation_given_weight {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (W : 𝓢((Fin m → ℝ), ℂ)) (hrep : CorrelationDampedRep F W)
    (σ : ℝ)
    (hSimplex : ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) → σ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0) :
    ∃ C : ℝ, ∃ n : ℕ, 0 ≤ C ∧
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin m → ℤ) (D : ℤ) (N : ℕ)
      (P : Finset ℕ) (f : (Fin m → ℕ) → ℝ) (Y M : ℝ) (E : ℕ → ℝ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      Real.exp (σ*L) ≤ N → 0 < Y → 0 ≤ M →
      (∀ d, (f d : ℂ) = F (WithLp.toLp 2 (fun i => Real.log (d i)/L))) →
      (∀ d ∈ boundedCorrelationTuples m N, |f d| ≤ M) → (∀ q, 0 ≤ E q) →
      (∀ p ∈ P, p.Prime ∧ N < p) →
      (∀ q ∈ squarefreeCorrelationModuli N, ∀ a < q, a.Coprime q →
        |logPrimeResidue P q a - Y / q.totient| ≤ E q) →
      let S : ℂ := ∏' p : ℕ, singularPrimeFactor m h p
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      let main : ℂ := (scale*S) * ∫ y, W y * repeatedCoordinateKernel h y
      |divisorCorrelation P (boundedCorrelationTuples m N) h f / Y - main.re| ≤
        M * (∑ q ∈ squarefreeCorrelationModuli N,
          ((2 ^ m) ^ q.primeFactors.card : ℕ) * E q) / Y +
          C * (Real.log L)^n * (‖scale‖ / Real.sqrt L) := by
  classical
  obtain ⟨C,n,hC,hfourier⟩ := compact_test_density_asymptotic_given F W hrep
  refine ⟨C,n,hC,?_⟩
  filter_upwards [hfourier, eventually_gt_atTop (0:ℝ)] with L hfourierL hL
  intro h D N P f Y M E hD hDexp hshift hDbound hN hY hM hF hFbound hE hP hAP
  let S : ℂ := ∏' p : ℕ, singularPrimeFactor m h p
  let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
  let main : ℂ := (scale*S) * ∫ y, W y * repeatedCoordinateKernel h y
  let η : ℝ := C * (Real.log L)^n * (‖scale‖ / Real.sqrt L)
  have hEval : |divisorDensity (boundedCorrelationTuples m N) h f - main.re| ≤ η := by
    have hb := hfourierL h D hD hDexp hshift hDbound
    have heq := simplex_divisorDensity_eq_full_tsum h L σ N F f hL hN hF hSimplex
    rw [← heq] at hb
    have hre := Complex.abs_re_le_norm ((divisorDensity (boundedCorrelationTuples m N) h f : ℂ) - main)
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    exact hre.trans hb
  apply divisorCorrelation_transfer P (squarefreeCorrelationModuli N)
    (boundedCorrelationTuples m N) h f Y M main.re η E hY hM hFbound hE
  · exact fun q hq => (mem_Icc.mp (mem_filter.mp hq).1).1
  · intro d hd
    obtain ⟨_,hsf,hprod⟩ := mem_filter.mp (show d ∈ supportedDivisorTuples _ N from hd)
    exact ⟨correlationModulus_mem_cutoff d hsf hprod,hsf⟩
  · exact fun p hp => ⟨(hP p hp).1, fun q hq =>
      (mem_Icc.mp (mem_filter.mp hq).1).2.trans_lt (hP p hp).2⟩
  · exact hAP
  · exact hEval


#print axioms simplex_prime_correlation_given_weight
end PrimeShifts
