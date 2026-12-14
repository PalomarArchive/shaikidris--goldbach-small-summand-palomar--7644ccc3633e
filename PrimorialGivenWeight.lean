module
public import PrimorialCorrelation
public import CorrelationGivenWeight
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- The primorial density Fourier identity with the prescribed damped weight. -/
theorem compact_test_primorial_density_fourier_given {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (W : 𝓢((Fin m → ℝ), ℂ)) (hrep : CorrelationDampedRep F W) :
    ∀ (h : Fin m → ℤ) (L : ℝ) (K : ℕ), 0 < L →
      (∑' d : Fin m → ℕ, if ∀ i, (d i).Coprime (primorial K) then
        ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (primeTupleDensity h d : ℂ)) *
          F (WithLp.toLp 2 (fun i => Real.log (d i) / L)) else 0) =
      ∫ y : Fin m → ℝ, W y * (∑' d : Fin m → ℕ,
        if ∀ i, (d i).Coprime (primorial K) then divisorFourierTerm h
          (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) d else 0) := by
  classical
  have hW := compact_test_divisor_fourier_given F W hrep
  intro h L K hL
  simp_rw [← primorialDivisorFourierTerm_eq_coprime]
  rw [← primorialDivisorSeries_integral_exchange volume W h (primeCutoff K) L hL]
  apply tsum_congr
  intro d
  by_cases hc : ∀ i, (d i).Coprime (primorial K)
  · simp only [primorialDivisorFourierTerm_eq_coprime]
    simp_rw [if_pos hc]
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
  · simp only [hc, if_false, primorialDivisorFourierTerm_eq_coprime, mul_zero, integral_zero]



theorem compact_test_primorial_density_relative_given {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (W : 𝓢((Fin m → ℝ), ℂ)) (hrep : CorrelationDampedRep F W)
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ C₀ C₁ C₂ Cw T U : ℝ, ∃ N : ℕ,
      0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ Cw ∧ 0 ≤ T ∧ 0 ≤ U ∧
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin m → ℤ) (D : ℤ) (K : ℕ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      3 ≤ K → 1 ≤ Real.log K → K ≤ ⌈L⌉₊ → Real.log (2*(D:ℝ)) ≤ A*K →
      let B : ℂ := ((primorial K : ℂ) / (Nat.totient (primorial K) : ℂ)) ^ (shiftValues h).card
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      ‖(∑' d : Fin m → ℕ, if ∀ i, (d i).Coprime (primorial K) then
        ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (primeTupleDensity h d : ℂ)) *
          F (WithLp.toLp 2 (fun i => Real.log (d i) / L)) else 0) -
        (scale*B) * ∫ y, W y * repeatedCoordinateKernel h y‖ ≤
        ‖scale*B‖ * (Cw*(C₀/Real.log K +
          (C₁+(1+C₀+C₁)*C₂)*(Real.log L)^N/Real.sqrt L) +
          T/Real.sqrt L + U/Real.sqrt L) := by
  classical
  let M : ℕ := m+2
  have hW := compact_test_primorial_density_fourier_given F W hrep
  obtain ⟨C₀,C₁,C₂,Cw,N,hC₀,hC₁,hC₂,hCw,hbox⟩ := primorialDivisorSeries_box_relative m A hA volume W
  obtain ⟨Ct,hCt,htail⟩ := primorialDivisorSeries_box_tail m M volume W
  obtain ⟨Ck,hCk,hkernel⟩ := repeatedCoordinateKernel_box_tail volume W (2*M)
  let T : ℝ := Ct^(2^(m+1) : ℕ) *
    ∫ y, ‖y‖^(2*((2^(m+1) : ℕ)+M)) * ‖W y‖
  let U : ℝ := Ck * ∫ y, ‖y‖^(2*M)*‖W y‖ + ‖y‖^(2*M+2^m)*‖W y‖
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  refine ⟨C₀,C₁,C₂,Cw,T,U,N,hC₀,hC₁,hC₂,hCw,hT,hU,?_⟩
  filter_upwards [hbox,htail,eventually_ge_atTop (1:ℝ)] with L hboxL htailL hL
  intro h D K hD hDexp hshift hbound hK hlogK hKL hscale
  have hL0 : 0 < L := by linarith
  have hsqrt0 : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
  let B : ℂ := ((primorial K : ℂ) / (Nat.totient (primorial K) : ℂ)) ^ (shiftValues h).card
  let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
  have hsplit := primorialDivisorSeries_full_error_split volume W h (primeCutoff K) (scale*B) L hL0
  have hb := hboxL h D K hD hDexp hshift hbound hK hlogK hKL hscale
  simp_rw [← primorialDivisorFourierTerm_eq_coprime] at hb
  have ht := htailL h (primeCutoff K)
  have hk := hkernel h (Real.sqrt L) hsqrt0
  have htailScale : 1/L^M ≤ ‖scale*B‖/Real.sqrt L := inverse_power_tail_le_primorial_scale h K L hL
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
    exact one_div_le_one_div_of_le hsqrt0 hh
  have ht' : (Ct^(2^(m+1) : ℕ) *
      ∫ y, ‖y‖^(2*((2^(m+1) : ℕ)+M)) * ‖W y‖) / L^M ≤
      T*(‖scale*B‖/Real.sqrt L) := by
    have hh := mul_le_mul_of_nonneg_left htailScale hT
    convert hh using 1 <;> dsimp [T] <;> ring
  have hk' : ‖scale*B‖ * ((Ck/(Real.sqrt L)^(2*M)) *
      ∫ y, ‖y‖^(2*M)*‖W y‖ + ‖y‖^(2*M+2^m)*‖W y‖) ≤
      ‖scale*B‖ * (U/Real.sqrt L) := by
    have hh := mul_le_mul_of_nonneg_left hv hU
    have hh' := mul_le_mul_of_nonneg_left hh (norm_nonneg (scale*B))
    convert hh' using 1 <;> dsimp [U] <;> ring
  have hall := hsplit.trans (add_le_add (add_le_add hb (ht.trans ht'))
    (mul_le_mul_of_nonneg_left hk (norm_nonneg _)))
  have hall' := hall.trans (add_le_add (le_refl _) hk')
  rw [hW h L K hL0]
  simp_rw [← primorialDivisorFourierTerm_eq_coprime]
  convert hall' using 1 <;> ring

#print axioms compact_test_primorial_density_fourier_given
#print axioms compact_test_primorial_density_relative_given

theorem compact_test_primorial_density_little_o_given {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (W : 𝓢((Fin m → ℝ), ℂ)) (hrep : CorrelationDampedRep F W)
    (A : ℝ) (hA : 0 ≤ A) (K : ℝ → ℕ) (hK : Tendsto K atTop atTop) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin m → ℤ) (D : ℤ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      3 ≤ K L → 1 ≤ Real.log (K L) → K L ≤ ⌈L⌉₊ →
      Real.log (2*(D:ℝ)) ≤ A*(K L) →
      let B : ℂ := ((primorial (K L) : ℂ) / (Nat.totient (primorial (K L)) : ℂ)) ^ (shiftValues h).card
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      ‖(∑' d : Fin m → ℕ, if ∀ i, (d i).Coprime (primorial (K L)) then
        ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (primeTupleDensity h d : ℂ)) *
          F (WithLp.toLp 2 (fun i => Real.log (d i) / L)) else 0) -
        (scale*B) * ∫ y, W y * repeatedCoordinateKernel h y‖ ≤ ‖scale*B‖ * ε := by
  classical
  obtain ⟨C₀,C₁,C₂,Cw,T,U,N,hC₀,hC₁,hC₂,hCw,hT,hU,hbound⟩ :=
    compact_test_primorial_density_relative_given F W hrep A hA
  intro ε hε
  have hlim := primorial_relative_error_tendsto_zero K hK C₀ C₁ C₂ Cw T U N
  have hevent : ∀ᶠ L : ℝ in atTop, Cw*(C₀/Real.log (K L) +
      (C₁+(1+C₀+C₁)*C₂)*(Real.log L)^N/Real.sqrt L) +
      T/Real.sqrt L + U/Real.sqrt L < ε := hlim.eventually (eventually_lt_nhds hε)
  filter_upwards [hbound,hevent] with L hboundL heventL
  intro h D hD hDexp hshift hDbound hK3 hlogK hKL hscale
  exact (hboundL h D (K L) hD hDexp hshift hDbound hK3 hlogK hKL hscale).trans
    (mul_le_mul_of_nonneg_left heventL.le (norm_nonneg _))


#print axioms compact_test_primorial_density_little_o_given

theorem compact_test_small_radius_density_little_o_given {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (W : 𝓢((Fin m → ℝ), ℂ)) (hrep : CorrelationDampedRep F W) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin m → ℤ) (D : ℤ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (D : ℝ) ≤ L^2 →
      (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      let K := smallRadiusCutoff L
      let B : ℂ := ((primorial K : ℂ) / (Nat.totient (primorial K) : ℂ)) ^ (shiftValues h).card
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      ‖(∑' d : Fin m → ℕ, if ∀ i, (d i).Coprime (primorial K) then
        ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (primeTupleDensity h d : ℂ)) *
          F (WithLp.toLp 2 (fun i => Real.log (d i) / L)) else 0) -
        (scale*B) * ∫ y, W y * repeatedCoordinateKernel h y‖ ≤ ‖scale*B‖ * ε := by
  classical
  have hW := compact_test_primorial_density_little_o_given F W hrep
    8 (by norm_num) smallRadiusCutoff smallRadiusCutoff_tendsto
  intro ε hε
  filter_upwards [hW ε hε,smallRadiusCutoff_admissible] with L hWL hadm
  intro h D hD hDexp hDle hshift hbound
  obtain ⟨hK,hlogK,hKL,hscale⟩ := hadm D hD hDle
  exact hWL h D hD hDexp hshift hbound hK hlogK hKL hscale


theorem compact_test_small_radius_density_little_o_no_exp_given {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (W : 𝓢((Fin m → ℝ), ℂ)) (hrep : CorrelationDampedRep F W) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin m → ℤ) (D : ℤ),
      1 ≤ D → (D : ℝ) ≤ L^2 →
      (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      let K := smallRadiusCutoff L
      let B : ℂ := ((primorial K : ℂ) / (Nat.totient (primorial K) : ℂ)) ^ (shiftValues h).card
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      ‖(∑' d : Fin m → ℕ, if ∀ i, (d i).Coprime (primorial K) then
        ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (primeTupleDensity h d : ℂ)) *
          F (WithLp.toLp 2 (fun i => Real.log (d i) / L)) else 0) -
        (scale*B) * ∫ y, W y * repeatedCoordinateKernel h y‖ ≤ ‖scale*B‖ * ε := by
  classical
  have hW := compact_test_small_radius_density_little_o_given F W hrep
  intro ε hε
  filter_upwards [hW ε hε, (Real.tendsto_exp_div_pow_atTop 2).eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℝ)] with L hWL hexp hL
  intro h D hD hDle hshift hbound
  have hL0 : 0 < L := by linarith
  have hexp' : L^2 ≤ Real.exp L := (one_le_div (pow_pos hL0 2)).mp hexp
  exact hWL h D hD (hDle.trans hexp') hDle hshift hbound


#print axioms compact_test_small_radius_density_little_o_no_exp_given

theorem simplex_conditioned_small_radius_correlation_given {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (Z : 𝓢((Fin m → ℝ), ℂ)) (hrep : CorrelationDampedRep F Z)
    (σ : ℝ)
    (hSimplex : ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) → σ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin m → ℤ) (D : ℤ) (N : ℕ)
      (P : Finset ℕ) (f : (Fin m → ℕ) → ℝ) (Y M : ℝ) (b : ℕ),
      1 ≤ D → (D : ℝ) ≤ L^2 → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      Real.exp (σ*L) ≤ N → 0 < Y → 0 ≤ M →
      (∀ d, (f d : ℂ) = F (WithLp.toLp 2 (fun i => Real.log (d i)/L))) →
      (∀ d ∈ boundedCorrelationTuples m N, |f d| ≤ M) →
      (∀ p ∈ P, p.Prime ∧ N < p) →
      let W := primorial (smallRadiusCutoff L)
      b < W → b.Coprime W →
      let T := (boundedCorrelationTuples m N).filter (fun d => ∀ i, (d i).Coprime W)
      let Q := (squarefreeCorrelationModuli N).filter (fun q => q.Coprime W)
      let B : ℂ := ((W : ℂ) / (Nat.totient W : ℂ)) ^ (shiftValues h).card
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      let main : ℂ := (scale*B) * ∫ y, Z y * repeatedCoordinateKernel h y
      |divisorCorrelation (P.filter (fun p => p % W = b)) T h f /
        (Y / (Nat.totient W : ℝ)) - main.re| ≤
        M * (∑ q ∈ Q, ((2 ^ m) ^ q.primeFactors.card : ℕ) *
          maxReducedProgressionError P Y (q*W)) / (Y / (Nat.totient W : ℝ)) +
          ‖scale*B‖ * ε := by
  classical
  have hA := compact_test_small_radius_density_little_o_no_exp_given F Z hrep
  intro ε hε
  filter_upwards [hA ε hε, eventually_gt_atTop (0:ℝ)] with L hAL hL
  intro h D N P f Y M b hD hDle hshift hbound hN hY hM hmatch hf hp
  intro W hb hbc
  let T := (boundedCorrelationTuples m N).filter (fun d => ∀ i, (d i).Coprime W)
  let Q := (squarefreeCorrelationModuli N).filter (fun q => q.Coprime W)
  let B : ℂ := ((W : ℂ) / (Nat.totient W : ℂ)) ^ (shiftValues h).card
  let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
  let main : ℂ := (scale*B) * ∫ y, Z y * repeatedCoordinateKernel h y
  have hW : 0 < W := primorial_pos _
  have hEval : |divisorDensity T h f - main.re| ≤ ‖scale*B‖ * ε := by
    have hfourier := hAL h D hD hDle hshift hbound
    have heq := simplex_primorial_density_eq_full_tsum h L σ N W F f hL hN hmatch hSimplex
    change ‖(∑' d : Fin m → ℕ, if ∀ i, (d i).Coprime W then
        ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (primeTupleDensity h d : ℂ)) *
          F (WithLp.toLp 2 (fun i => Real.log (d i) / L)) else 0) - main‖ ≤ ‖scale*B‖ * ε at hfourier
    rw [← heq] at hfourier
    have hre := Complex.abs_re_le_norm ((divisorDensity T h f : ℂ) - main)
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    exact hre.trans hfourier
  apply conditioned_correlation_transfer P Q T h f Y M main.re (‖scale*B‖*ε) W b
    hW hb hbc hY hM ?_ ?_ ?_ ?_ hEval
  · intro d hd
    exact hf d (Finset.mem_filter.mp hd).1
  · intro q hq
    exact ⟨(mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1, (mem_filter.mp hq).2⟩
  · intro d hd
    obtain ⟨hdb,hdc⟩ := Finset.mem_filter.mp hd
    obtain ⟨_,hsf,hprod⟩ := Finset.mem_filter.mp (show d ∈ supportedDivisorTuples _ N from hdb)
    exact ⟨Finset.mem_filter.mpr ⟨correlationModulus_mem_cutoff d hsf hprod,
      correlationModulus_coprime_of_coordinates d W hdc⟩, hsf⟩
  · intro p hp'
    refine ⟨(hp p hp').1, ?_⟩
    intro q hq
    exact (mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).2.trans_lt (hp p hp').2


#print axioms simplex_conditioned_small_radius_correlation_given
end PrimeShifts
