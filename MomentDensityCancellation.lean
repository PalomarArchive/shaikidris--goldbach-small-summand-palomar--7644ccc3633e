module
public import MomentDensityScaling
@[expose] public section
namespace PrimeShifts
open MeasureTheory

/-- The cutoff-deletion bracket for the manuscript's density w_K.
Integrability assumptions are explicit and must be discharged by the smooth
compactly supported construction of g and χ. -/
theorem scaled_density_cutoff_cancellation (g χ : ℝ → ℝ) (K Λ B x : ℝ)
    (hK : 0 < K) (hΛ : 0 < Λ)
    (hg : ∀ u, 0 ≤ g u)
    (hmass : ∫ u, g u = Real.sqrt Λ) (hsquare : ∫ u, (g u)^2 = 1)
    (hlip : ∀ s t, |χ s - χ t| ≤ B * |s-t|)
    (hw : Integrable (fun u => K / Real.sqrt Λ * g (K*u)))
    (hshift : Integrable (fun u => (K / Real.sqrt Λ * g (K*u))*χ (x+u)))
    (hfirst : Integrable (fun u => |u| * (K / Real.sqrt Λ * g (K*u)))) :
    |χ x - ∫ u, (K / Real.sqrt Λ * g (K*u))*χ (x+u)| ≤
      (B / (K*Real.sqrt Λ)) * ∫ u, |u| * g u := by
  let w : ℝ → ℝ := fun u => K / Real.sqrt Λ * g (K*u)
  have hw0 : ∀ u, 0 ≤ w u := fun u => mul_nonneg (div_nonneg hK.le (Real.sqrt_nonneg Λ)) (hg _)
  have hw1 : ∫ u, w u = 1 := (scaled_cancellation_density g K Λ hK hΛ hmass hsquare).1
  have hmom : (∫ u, |u| * w u) = (1 / (K*Real.sqrt Λ)) * ∫ u, |u| * g u :=
    (scaled_cancellation_density g K Λ hK hΛ hmass hsquare).2.2
  have heq : χ x - ∫ u, w u * χ (x+u) =
      ∫ u, (χ x * w u - w u * χ (x+u)) := by
    rw [integral_sub (hw.const_mul _) hshift, integral_const_mul, hw1, mul_one]
  change |χ x - ∫ u, w u * χ (x+u)| ≤ _
  rw [heq]
  have hbound : ∀ u : ℝ, ‖χ x * w u - w u * χ (x+u)‖ ≤ B * (|u| * w u) := by
    intro u
    have h := hlip x (x+u)
    have hwabs : |w u| = w u := abs_of_nonneg (hw0 u)
    have hmul := mul_le_mul_of_nonneg_right h (hw0 u)
    rw [show χ x * w u - w u * χ (x+u) = (χ x - χ (x+u))*w u by ring,
      Real.norm_eq_abs, abs_mul, hwabs]
    have hh : |x - (x+u)| = |u| := by rw [show x-(x+u) = -u by ring, abs_neg]
    rw [hh] at hmul
    nlinarith
  have hh := norm_integral_le_of_norm_le (hfirst.const_mul B) (Filter.Eventually.of_forall hbound)
  rw [Real.norm_eq_abs, integral_const_mul, hmom] at hh
  convert hh using 1; ring

#print axioms scaled_density_cutoff_cancellation
end PrimeShifts
