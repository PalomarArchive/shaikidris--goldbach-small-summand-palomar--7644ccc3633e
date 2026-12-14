module
public import PrimorialRatioBound
@[expose] public section
namespace PrimeShifts

/-- The primorial retained-box error has a uniform relative form. -/
theorem primorial_box_error_absorb
    (b e h v E H V z r k : ℝ)
    (hb : 1 ≤ b) (he : 0 ≤ e) (hh : 0 ≤ h) (hv : 0 ≤ v)
    (hE : 0 ≤ E) (hH : 0 ≤ H) (hV : 0 ≤ V)
    (hz : 1 ≤ z) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hebound : e ≤ E/k) (hhbound : h ≤ H*z/r) (hvbound : v ≤ V/r) :
    b*e+h+(b*(1+e)+h)*v ≤
      b*(E/k + (H+(1+E+H)*V)*z/r) := by
  have hb0 : 0 ≤ b := by linarith
  have hz0 : 0 ≤ z := by linarith
  have hr0 : 0 < r := by linarith
  have heE : e ≤ E := hebound.trans (div_le_self hE hk)
  have hhHz : h ≤ H*z := hhbound.trans (div_le_self (by positivity) hr)
  have hbh : h ≤ b*(H*z/r) := by
    have hh1 := mul_le_mul_of_nonneg_right hb (show 0 ≤ H*z/r by positivity)
    nlinarith
  have hz1 : 1+E+H*z ≤ (1+E+H)*z := by
    nlinarith [mul_nonneg (show 0 ≤ 1+E by positivity) (sub_nonneg.mpr hz)]
  have hcore : b*(1+e)+h ≤ b*((1+E+H)*z) := by
    have h1 := mul_le_mul_of_nonneg_left (show 1+e ≤ 1+E by linarith) hb0
    have h2 := mul_le_mul_of_nonneg_left hz1 hb0
    nlinarith [mul_le_mul_of_nonneg_left hhHz hb0, mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ H*z by positivity)]
  have hprod := mul_le_mul hcore hvbound hv (by positivity : 0 ≤ b*((1+E+H)*z))
  have heprod := mul_le_mul_of_nonneg_left hebound hb0
  have hall := add_le_add (add_le_add heprod hbh) hprod
  convert hall using 1 <;> ring

#print axioms primorial_box_error_absorb
end PrimeShifts
