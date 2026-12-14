module
public import Goldbach.SquaredDivisorDensityFourier
@[expose] public section

/-! # Vanishing normalized error in the complete Fourier density -/

namespace GoldbachEvenClasses

open Finset Filter MeasureTheory PrimeShifts
open scoped Topology SchwartzMap

/-- A logarithmic-power bound on the zero-frequency coefficient makes the
normalized complete-density error vanish uniformly over the allowed shifts. -/
theorem integerDivisorSeries_fixedMask_vanishing_error (m : ℕ) (W : 𝓢((Fin m → ℝ), ℂ))
    (A : ℝ) (b : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (h : Fin m → ℤ) (D : ℤ) (S : Finset ℕ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      (∀ p ∈ S, p.Prime ∧ p ≤ ⌈L⌉₊) →
      let B := ∏' p : ℕ, integerPrimorialQuotientFactor m h (fun _ => 0) S p
      ‖B‖ ≤ A*(Real.log L)^b →
      ‖(L:ℂ)^(shiftValues h).card * (∫ y, W y *
          (∑' d : Fin m → ℕ, integerPrimorialDivisorFourierTerm h
            (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) S d)) -
          B * (∫ y, W y * repeatedCoordinateKernel h y)‖ ≤ ε := by
  obtain ⟨C₁,C₂,Cw,T,U,N,hC₁,hC₂,hCw,hT,hU,hMain⟩ := integerDivisorSeries_fixedMask_full_bound m W
  let H (L : ℝ) := C₁*(Real.log L)^N/Real.sqrt L
  let V (L : ℝ) := C₂/Real.sqrt L
  let B₁ (L : ℝ) := A*(Real.log L)^b
  have hH : Tendsto H atTop (𝓝 0) := by
    simpa [H,mul_div_assoc] using (tendsto_log_pow_div_sqrt N).const_mul C₁
  have hV : Tendsto V atTop (𝓝 0) := by
    simpa [V,mul_div_assoc,div_eq_mul_inv] using (tendsto_log_pow_div_sqrt 0).const_mul C₂
  have hBV : Tendsto (fun L => B₁ L * V L) atTop (𝓝 0) := by
    have ht := (tendsto_log_pow_div_sqrt b).const_mul (A*C₂)
    rw [mul_zero] at ht
    convert ht using 1
    ext L
    simp only [B₁,V]
    ring
  have hTend : Tendsto (fun L : ℝ => (Real.log L)^b/L) atTop (𝓝 0) := by
    have ht := (isLittleO_log_rpow_rpow_atTop (b:ℝ) (show (0:ℝ)<1 by norm_num)).tendsto_div_nhds_zero
    simpa only [Real.rpow_natCast,Real.rpow_one] using ht
  have hBU : Tendsto (fun L => B₁ L * U / L) atTop (𝓝 0) := by
    have ht := hTend.const_mul (A*U)
    rw [mul_zero] at ht
    convert ht using 1
    ext L
    simp only [B₁]
    ring
  have hT' : Tendsto (fun L : ℝ => T/L) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul T
  have hError : Tendsto (fun L => Cw * (H L+(B₁ L+H L)*V L)+(T+B₁ L*U)/L) atTop (𝓝 0) := by
    have ht := ((hH.add (hBV.add (hH.mul hV))).const_mul Cw).add (hT'.add hBU)
    simpa [add_mul,add_div] using ht
  filter_upwards [hMain, hError.eventually (eventually_lt_nhds hε), eventually_ge_atTop (1:ℝ)]
    with L hMain hErr hL h D S hD hDexp hh hBound hS B hB
  have hV' : 0 ≤ V L := div_nonneg hC₂ (Real.sqrt_nonneg _)
  refine (hMain h D S hD hDexp hh hBound hS).trans ?_
  apply le_trans _ hErr.le
  change Cw * (H L+(‖B‖+H L)*V L)+(T+‖B‖*U)/L ≤ _
  have hB' : ‖B‖ ≤ B₁ L := hB
  have hFirst : (‖B‖+H L)*V L ≤ (B₁ L+H L)*V L :=
    mul_le_mul_of_nonneg_right (add_le_add hB' le_rfl) hV'
  have hSecond : (T+‖B‖*U)/L ≤ (T+B₁ L*U)/L :=
    div_le_div_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hB' hU)) (zero_le_one.trans hL)
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hFirst) hCw) hSecond

end GoldbachEvenClasses
