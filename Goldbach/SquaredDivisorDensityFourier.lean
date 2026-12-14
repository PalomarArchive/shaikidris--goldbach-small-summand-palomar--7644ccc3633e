module
public import Goldbach.IntegerPrimorialFullIntegral
public import Goldbach.IntegerPrimorialPolylog
public import Goldbach.IntegerGivenWeight
@[expose] public section

/-! # The complete divisor density with a fixed set of excluded primes -/

namespace GoldbachEvenClasses

open Finset Filter MeasureTheory PrimeShifts
open scoped Topology SchwartzMap

/-- The retained-box estimate keeps the actual zero-frequency coefficient.
The excluded primes may be absent or fixed while the cutoff grows. -/
theorem integerDivisorSeries_fixedMask_box_bound (m : ℕ) (W : 𝓢((Fin m → ℝ), ℂ)) :
    ∃ C₁ C₂ Cw : ℝ, ∃ N : ℕ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ Cw ∧
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin m → ℤ) (D : ℤ) (S : Finset ℕ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      (∀ p ∈ S, p.Prime ∧ p ≤ ⌈L⌉₊) →
      let H := C₁ * (Real.log L)^N / Real.sqrt L
      let V := C₂ / Real.sqrt L
      let B := ∏' p : ℕ, integerPrimorialQuotientFactor m h (fun _ => 0) S p
      let scale := (L : ℂ)^(-((shiftValues h).card : ℤ))
      ‖∫ y, (if ∀ i, |y i| ≤ Real.sqrt L then
        W y * ((∑' d : Fin m → ℕ, integerPrimorialDivisorFourierTerm h
          (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) S d) -
          scale*B*repeatedCoordinateKernel h y) else 0)‖ ≤
        (‖scale‖ * (H+(‖B‖+H)*V)) * Cw := by
  classical
  obtain ⟨C₁,C₂,N,hC₁,hC₂,hbox⟩ := integerPrimorialDensity_fourierBox_polylog m
  obtain ⟨Cw,hCw,hkernel⟩ := repeatedCoordinateKernel_uniform_integral_bound volume W
  refine ⟨C₁,C₂,Cw,N,hC₁,hC₂,hCw,?_⟩
  filter_upwards [hbox, eventually_ge_atTop (1 : ℝ)] with L hboxL hL
  intro h D S hD hDexp hshift hbound hS H V B scale
  let E := ‖scale‖ * (H+(‖B‖+H)*V)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hH : 0 ≤ H :=
    div_nonneg (mul_nonneg hC₁ (pow_nonneg (Real.log_nonneg hL) _)) (Real.sqrt_nonneg _)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hweight : Integrable (fun y => E * ‖W y * repeatedCoordinateKernel h y‖) :=
    ((repeatedCoordinateKernel_schwartz_integrable volume W h).norm).const_mul E
  apply (norm_integral_le_of_norm_le hweight ?_).trans
  swap
  · filter_upwards with y
    by_cases hy : ∀ i, |y i| ≤ Real.sqrt L
    · rw [ite_eq_left hy]
      let s : Fin m → ℂ := fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)
      let Q := ∑' d : Fin m → ℕ, integerPrimorialDivisorFourierTerm h s S d
      let T := repeatedCoordinateKernel h y
      have hs (i : Fin m) : 1/L ≤ (s i).re := by
        dsimp [s]
        rw [Complex.div_ofReal_re]
        simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
        exact le_rfl
      have heuler := integerPrimorialDivisorFourierTerm_tsum_eq_euler h s S
        (fun p hp => (hS p hp).1) (1/L) (one_div_pos.mpr hL₀) hs
      obtain ⟨eH,eV,heq,hErr,hVErr⟩ := hboxL h y D S hD hDexp hS hshift hbound hy
      have heq' : Q = (B+eH)*((scale*T)*(1+eV)) := by
        rw [show Q = _ from heuler]
        simpa [s,B,scale,T,repeatedCoordinateKernel] using heq
      have hid : Q-scale*B*T = (scale*T)*(eH+(B+eH)*eV) := by rw [heq']; ring
      have hc : ‖eH+(B+eH)*eV‖ ≤ H+(‖B‖+H)*V := by
        have hsum : ‖B+eH‖ ≤ ‖B‖+H := (norm_add_le _ _).trans (add_le_add le_rfl hErr)
        apply (norm_add_le _ _).trans
        rw [norm_mul]
        exact add_le_add hErr (mul_le_mul hsum hVErr (norm_nonneg _) (by positivity))
      change ‖W y * (Q-scale*B*T)‖ ≤ E * ‖W y * T‖
      rw [hid]
      simp only [norm_mul]
      dsimp [E]
      calc
        _ = (‖W y‖ * (‖scale‖*‖T‖)) * ‖eH+(B+eH)*eV‖ := by ring
        _ ≤ (‖W y‖ * (‖scale‖*‖T‖)) * (H+(‖B‖+H)*V) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
        _ = _ := by ring
    · rw [ite_eq_right hy, norm_zero]
      exact mul_nonneg hE (norm_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hkernel h) hE

/-- Outside the retained box, both tails are smaller by a power of the
cutoff logarithm, even after the complete density is normalized. -/
theorem integerDivisorSeries_fixedMask_full_bound (m : ℕ) (W : 𝓢((Fin m → ℝ), ℂ)) :
    ∃ C₁ C₂ Cw T U : ℝ, ∃ N : ℕ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ Cw ∧ 0 ≤ T ∧ 0 ≤ U ∧
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin m → ℤ) (D : ℤ) (S : Finset ℕ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      (∀ p ∈ S, p.Prime ∧ p ≤ ⌈L⌉₊) →
      let H := C₁ * (Real.log L)^N / Real.sqrt L
      let V := C₂ / Real.sqrt L
      let B := ∏' p : ℕ, integerPrimorialQuotientFactor m h (fun _ => 0) S p
      ‖(L:ℂ)^(shiftValues h).card * (∫ y, W y *
          (∑' d : Fin m → ℕ, integerPrimorialDivisorFourierTerm h
            (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) S d)) -
          B * (∫ y, W y * repeatedCoordinateKernel h y)‖ ≤
        Cw * (H+(‖B‖+H)*V) + (T+‖B‖*U)/L := by
  let M := m+1
  obtain ⟨C₁,C₂,Cw,N,hC₁,hC₂,hCw,hbox⟩ := integerDivisorSeries_fixedMask_box_bound m W
  obtain ⟨Ct,hCt,htail⟩ := integerPrimorialDivisorSeries_box_tail m M volume W
  obtain ⟨Ck,hCk,hkernel⟩ := repeatedCoordinateKernel_box_tail volume W (2*M)
  let T : ℝ := Ct^(2^(m+1):ℕ) * ∫ y, ‖y‖^(2*((2^(m+1):ℕ)+M)) * ‖W y‖
  let U : ℝ := Ck * ∫ y, ‖y‖^(2*M)*‖W y‖ + ‖y‖^(2*M+2^m)*‖W y‖
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  refine ⟨C₁,C₂,Cw,T,U,N,hC₁,hC₂,hCw,hT,hU,?_⟩
  filter_upwards [hbox,htail,eventually_ge_atTop (1:ℝ)] with L hboxL htailL hL
  intro h D S hD hDexp hshift hbound hS H V B
  let n := (shiftValues h).card
  let scale := (L:ℂ)^(-(n:ℤ))
  let A := ∫ y, W y * (∑' d : Fin m → ℕ, integerPrimorialDivisorFourierTerm h
    (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) S d)
  let J := ∫ y, W y * repeatedCoordinateKernel h y
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hLn : (L:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL₀.ne'
  have hs : (L:ℂ)^n * scale = 1 := by
    dsimp [scale]
    rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hLn)]
  have hnorm : L^n * ‖scale‖ = 1 := by
    simpa only [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hL₀.le,norm_one] using
      (congrArg norm hs)
  have hn : n ≤ m := by
    unfold n shiftValues
    exact card_image_le.trans (by simp)
  have hratio : L^n / L^M ≤ 1/L := by
    calc
      _ ≤ L^m / L^M := div_le_div_of_nonneg_right (pow_le_pow_right₀ hL hn) (by positivity)
      _ = 1/L := by dsimp [M]; rw [pow_succ]; field_simp
  have hsmall : 1/L^M ≤ 1/L := by
    apply one_div_le_one_div_of_le hL₀
    simpa using (pow_le_pow_right₀ hL (show 1 ≤ M by dsimp [M]; omega))
  have hb := hboxL h D S hD hDexp hshift hbound hS
  have ht := htailL h S
  have hk := hkernel h (Real.sqrt L) (Real.sqrt_pos.2 hL₀)
  rw [show (Real.sqrt L)^(2*M) = L^M by rw [pow_mul, Real.sq_sqrt hL₀.le]] at hk
  have hk' : _ ≤ U/L^M := hk.trans_eq (by dsimp [U]; rw [div_mul_eq_mul_div])
  have hf := (integerPrimorialDivisorSeries_full_error_split volume W h S (scale*B) L hL₀).trans
    (add_le_add (add_le_add hb ht) (mul_le_mul_of_nonneg_left hk' (norm_nonneg _)))
  change ‖(L:ℂ)^n * A - B*J‖ ≤ Cw * (H+(‖B‖+H)*V)+(T+‖B‖*U)/L
  have hid : (L:ℂ)^n * A - B*J = (L:ℂ)^n * (A-scale*B*J) := by
    rw [mul_sub]
    congr 1
    calc
      _ = ((L:ℂ)^n*scale)*B*J := by rw [hs,one_mul]
      _ = _ := by ring
  rw [hid, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hL₀.le]
  calc
    _ ≤ L^n * ((‖scale‖ * (H+(‖B‖+H)*V))*Cw + T/L^M + ‖scale*B‖*(U/L^M)) :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    _ = Cw * (H+(‖B‖+H)*V) + T*(L^n/L^M) + (‖B‖*U)*(1/L^M) := by
      rw [norm_mul]
      calc
        _ = (L^n*‖scale‖) * (Cw*(H+(‖B‖+H)*V)) + T*(L^n/L^M) +
            (L^n*‖scale‖) * ((‖B‖*U)*(1/L^M)) := by ring
        _ = _ := by simp [hnorm]
    _ ≤ _ := by
      rw [add_div]
      have hT' : T*(L^n/L^M) ≤ T/L := by
        simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hratio hT
      have hU' : (‖B‖*U)*(1/L^M) ≤ (‖B‖*U)/L := by
        simpa only [← mul_div_assoc, mul_one] using
          mul_le_mul_of_nonneg_left hsmall (show 0 ≤ ‖B‖*U by positivity)
      rw [← add_assoc]
      exact add_le_add (add_le_add le_rfl hT') hU'

end GoldbachEvenClasses
