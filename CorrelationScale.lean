module
public import CorrelationDensityEstimate
@[expose] public section
namespace PrimeShifts
open Finset

/-- The analytic scale is precisely the inverse t-th power of L. -/
theorem norm_complex_negative_nat_power (L : ℝ) (t : ℕ) (hL : 0 ≤ L) :
    ‖(L:ℂ)^(-(t:ℤ))‖ = 1/L^t := by
  rw [norm_zpow, zpow_neg, zpow_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL]
  exact (one_div _).symm

/-- There can be no more distinct shifts than divisor coordinates. -/
theorem shiftValues_card_le_dimension {m : ℕ} (h : Fin m → ℤ) :
    (shiftValues h).card ≤ m := by
  unfold shiftValues
  exact (Finset.card_image_le).trans (by simp)

/-- Choosing M=m+2 absorbs an inverse-power Fourier tail into the
L^(-t-1/2) scale uniformly in every shift pattern. -/
theorem inverse_power_tail_le_shift_scale {m : ℕ} (h : Fin m → ℤ)
    (L : ℝ) (hL : 1 ≤ L) :
    1 / L^(m+2) ≤ ‖(L:ℂ)^(-((shiftValues h).card:ℤ))‖ / Real.sqrt L := by
  have hL0 : 0 < L := by linarith
  have hsqrt0 : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
  have hsqrt : Real.sqrt L ≤ L := by
    have hh := Real.sq_sqrt hL0.le
    have hp := Real.sqrt_nonneg L
    nlinarith
  have hcard := shiftValues_card_le_dimension h
  have hpow : L^(shiftValues h).card ≤ L^m := pow_le_pow_right₀ hL hcard
  have hpow0 : 0 ≤ L^(shiftValues h).card := by positivity
  have hpow1 : 1 ≤ L^m := one_le_pow₀ hL
  rw [norm_complex_negative_nat_power L _ hL0.le]
  rw [div_div]
  apply one_div_le_one_div_of_le (by positivity)
  rw [pow_add]
  nlinarith [mul_le_mul hpow hsqrt (by positivity : 0 ≤ Real.sqrt L) (by positivity : 0 ≤ L^m),
    sq_nonneg (L-1), mul_nonneg (sub_nonneg.mpr hpow1) (show 0 ≤ L^2-L by nlinarith)]

#print axioms inverse_power_tail_le_shift_scale
#print axioms norm_complex_negative_nat_power
#print axioms shiftValues_card_le_dimension
end PrimeShifts
