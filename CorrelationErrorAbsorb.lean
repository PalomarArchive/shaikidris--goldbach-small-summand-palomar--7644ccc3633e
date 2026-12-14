module
public import CorrelationScale
@[expose] public section
namespace PrimeShifts

/-- Algebraic absorption of the box error and two Fourier tails into a
single inverse-square-root, logarithmic-power error. -/
theorem absorb_fourier_errors
    (C K A Cs T U scale z r u v : ℝ) (N Ns : ℕ)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hA : 0 ≤ A) (hCs : 0 ≤ Cs)
    (hT : 0 ≤ T) (hU : 0 ≤ U) (hscale : 0 ≤ scale)
    (hz : 1 ≤ z) (hr : 1 ≤ r) (hv0 : 0 ≤ v) (hu : u ≤ scale/r) (hv : v ≤ 1/r) :
    (scale * (C*z^N/r + (Cs*z^Ns+C*z^N/r)*(K/r)))*A + T*u +
       (scale*(Cs*z^Ns))*(U*v) ≤
      (A*(C+(Cs+C)*K)+T+Cs*U) * z^(N+Ns) * (scale/r) := by
  have hr0 : 0 < r := by linarith
  have hz0 : 0 ≤ z := by linarith
  have hp1 : z^N ≤ z^(N+Ns) := pow_le_pow_right₀ hz (Nat.le_add_right N Ns)
  have hp2 : z^Ns ≤ z^(N+Ns) := pow_le_pow_right₀ hz (Nat.le_add_left Ns N)
  have hp : 0 ≤ z^(N+Ns) := by positivity
  have hH : C*z^N/r ≤ C*z^(N+Ns) := by
    calc
      _ ≤ C*z^N := by exact div_le_self (by positivity) hr
      _ ≤ C*z^(N+Ns) := mul_le_mul_of_nonneg_left hp1 hC
  have hHdiv : C*z^N/r ≤ C*z^(N+Ns)/r :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 hC) hr0.le
  have hS : Cs*z^Ns ≤ Cs*z^(N+Ns) := mul_le_mul_of_nonneg_left hp2 hCs
  have hV : K/r ≤ K := by exact div_le_self hK hr
  have hinner : Cs*z^Ns+C*z^N/r ≤ (Cs+C)*z^(N+Ns) := by nlinarith
  have hprod := mul_le_mul_of_nonneg_right hinner (div_nonneg hK hr0.le)
  have hbox : (C*z^N/r + (Cs*z^Ns+C*z^N/r)*(K/r)) ≤
      (C+(Cs+C)*K)*z^(N+Ns)/r := by
    have hh := add_le_add hHdiv hprod
    convert hh using 1 <;> ring
  have ht : T*u ≤ T*(scale/r) := mul_le_mul_of_nonneg_left hu hT
  have hv' : U*v ≤ U/r := by
    have hh := mul_le_mul_of_nonneg_left hv hU
    convert hh using 1 <;> ring
  have hfirst : scale*(Cs*z^Ns) ≤ scale*(Cs*z^(N+Ns)) :=
    mul_le_mul_of_nonneg_left hS hscale
  have hthird : (scale*(Cs*z^Ns))*(U*v) ≤ (Cs*U)*z^(N+Ns)*(scale/r) := by
    have hh := mul_le_mul hfirst hv' (mul_nonneg hU hv0) (by positivity : 0 ≤ scale*(Cs*z^(N+Ns)))
    convert hh using 1 <;> ring
  have hb := mul_le_mul_of_nonneg_left hbox (mul_nonneg hscale hA)
  have hz1 : 1 ≤ z^(N+Ns) := one_le_pow₀ hz
  have ht' := mul_le_mul_of_nonneg_left hz1 (show 0 ≤ T*(scale/r) by positivity)
  have hall := add_le_add (add_le_add hb (ht.trans (by simpa using ht'))) hthird
  convert hall using 1 <;> ring

#print axioms absorb_fourier_errors
end PrimeShifts
