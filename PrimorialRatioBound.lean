module
public import PrimorialDensityEstimate
public import CorrelationScale
@[expose] public section
namespace PrimeShifts

/-- The primorial-to-totient factor and its nonnegative powers are at least
one, allowing absolute tails to be absorbed into the relative scale. -/
theorem primorial_totient_ratio_norm_ge_one (K t : ℕ) :
    1 ≤ ‖((primorial K : ℂ) / (Nat.totient (primorial K) : ℂ)) ^ t‖ := by
  have hp : 0 < primorial K := primorial_pos _
  have hphi : 0 < Nat.totient (primorial K) := Nat.totient_pos.mpr (by omega)
  have hle : Nat.totient (primorial K) ≤ primorial K := Nat.totient_le _
  have hpR : 0 < (primorial K : ℝ) := by exact_mod_cast hp
  have hphiR : 0 < (Nat.totient (primorial K) : ℝ) := by exact_mod_cast hphi
  have hleR : (Nat.totient (primorial K) : ℝ) ≤ (primorial K : ℝ) := by exact_mod_cast hle
  have hr : 1 ≤ (primorial K : ℝ) / (Nat.totient (primorial K) : ℝ) := (one_le_div hphiR).2 hleR
  rw [norm_pow, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  exact one_le_pow₀ hr

/-- The absolute Fourier tail is dominated by the primorial main-term
scale, uniformly over shift patterns and cutoffs. -/
theorem inverse_power_tail_le_primorial_scale {m : ℕ} (h : Fin m → ℤ)
    (K : ℕ) (L : ℝ) (hL : 1 ≤ L) :
    1 / L^(m+2) ≤
      ‖(L:ℂ)^(-((shiftValues h).card:ℤ)) *
        (((primorial K : ℂ) / (Nat.totient (primorial K) : ℂ)) ^ (shiftValues h).card)‖ /
          Real.sqrt L := by
  have hscale := inverse_power_tail_le_shift_scale h L hL
  have hb := primorial_totient_ratio_norm_ge_one K (shiftValues h).card
  have hm := mul_le_mul_of_nonneg_left hb (norm_nonneg ((L:ℂ)^(-((shiftValues h).card:ℤ))))
  rw [norm_mul]
  apply hscale.trans
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg L)
  simpa using hm

#print axioms inverse_power_tail_le_primorial_scale

#print axioms primorial_totient_ratio_norm_ge_one
end PrimeShifts
