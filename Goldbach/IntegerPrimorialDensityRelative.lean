module
public import Goldbach.IntegerPrimorialBoxRelative
public import Goldbach.IntegerPrimorialFullIntegral
public import Goldbach.IntegerPrimorialDensity
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory PrimeShifts
open scoped Topology SchwartzMap ContDiff

/-- Full primorial density-sum estimate with explicit relative box and
Fourier-tail errors. -/
theorem compact_test_integer_primorial_density_relative {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F)
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ W : 𝓢((Fin m → ℝ), ℂ), ∃ C₀ C₁ C₂ Cw T U : ℝ, ∃ N : ℕ,
      0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ Cw ∧ 0 ≤ T ∧ 0 ≤ U ∧
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin m → ℤ) (D : ℤ) (K : ℕ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      3 ≤ K → 1 ≤ Real.log K → K ≤ ⌈L⌉₊ → Real.log (2*(D:ℝ)) ≤ A*K →
      let B : ℂ := ((primorial K : ℂ) / (Nat.totient (primorial K) : ℂ)) ^ (shiftValues h).card
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      ‖(∑' d : Fin m → ℕ, if ∀ i, (d i).Coprime (primorial K) then
        ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (integerTupleDensity h d : ℂ)) *
          F (WithLp.toLp 2 (fun i => Real.log (d i) / L)) else 0) -
        (scale*B) * ∫ y, W y * repeatedCoordinateKernel h y‖ ≤
        ‖scale*B‖ * (Cw*(C₀/Real.log K +
          (C₁+(1+C₀+C₁)*C₂)*(Real.log L)^N/Real.sqrt L) +
          T/Real.sqrt L + U/Real.sqrt L) := by
  classical
  let M : ℕ := m+2
  obtain ⟨W,hW⟩ := compact_test_integer_primorial_density_fourier F hcompact hsmooth
  obtain ⟨C₀,C₁,C₂,Cw,N,hC₀,hC₁,hC₂,hCw,hbox⟩ := integerPrimorialDivisorSeries_box_relative m A hA volume W
  obtain ⟨Ct,hCt,htail⟩ := integerPrimorialDivisorSeries_box_tail m M volume W
  obtain ⟨Ck,hCk,hkernel⟩ := repeatedCoordinateKernel_box_tail volume W (2*M)
  let T : ℝ := Ct^(2^(m+1) : ℕ) *
    ∫ y, ‖y‖^(2*((2^(m+1) : ℕ)+M)) * ‖W y‖
  let U : ℝ := Ck * ∫ y, ‖y‖^(2*M)*‖W y‖ + ‖y‖^(2*M+2^m)*‖W y‖
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  refine ⟨W,C₀,C₁,C₂,Cw,T,U,N,hC₀,hC₁,hC₂,hCw,hT,hU,?_⟩
  filter_upwards [hbox,htail,eventually_ge_atTop (1:ℝ)] with L hboxL htailL hL
  intro h D K hD hDexp hshift hbound hK hlogK hKL hscale
  have hL0 : 0 < L := by linarith
  have hsqrt0 : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
  let B : ℂ := ((primorial K : ℂ) / (Nat.totient (primorial K) : ℂ)) ^ (shiftValues h).card
  let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
  have hsplit := integerPrimorialDivisorSeries_full_error_split volume W h (primeCutoff K) (scale*B) L hL0
  have hb := hboxL h D K hD hDexp hshift hbound hK hlogK hKL hscale
  simp_rw [← integerPrimorialDivisorFourierTerm_eq_coprime] at hb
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
  simp_rw [← integerPrimorialDivisorFourierTerm_eq_coprime]
  convert hall' using 1 <;> ring

#print axioms compact_test_integer_primorial_density_relative
end GoldbachEvenClasses
