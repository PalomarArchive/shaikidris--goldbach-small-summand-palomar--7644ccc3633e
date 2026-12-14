module
public import MomentDensityCancellation
@[expose] public section
namespace PrimeShifts
open MeasureTheory

/-- Continuous compact support discharges all three integrability
assumptions of the scaled-density cancellation estimate. -/
theorem smooth_scaled_density_cutoff_cancellation (g χ : ℝ → ℝ) (K Λ B x : ℝ)
    (hK : 0 < K) (hΛ : 0 < Λ)
    (hg : ∀ u, 0 ≤ g u) (hgcont : Continuous g) (hgcompact : HasCompactSupport g)
    (hχcont : Continuous χ)
    (hmass : ∫ u, g u = Real.sqrt Λ) (hsquare : ∫ u, (g u)^2 = 1)
    (hlip : ∀ s t, |χ s - χ t| ≤ B * |s-t|) :
    |χ x - ∫ u, (K / Real.sqrt Λ * g (K*u))*χ (x+u)| ≤
      (B / (K*Real.sqrt Λ)) * ∫ u, |u| * g u := by
  have hgc : Continuous (fun u : ℝ => g (K*u)) := hgcont.comp (continuous_const.mul continuous_id)
  have hgsc : HasCompactSupport (fun u : ℝ => g (K*u)) := by
    simpa only [smul_eq_mul] using hgcompact.comp_smul (ne_of_gt hK)
  have hwc : Continuous (fun u : ℝ => K / Real.sqrt Λ * g (K*u)) := continuous_const.mul hgc
  have hwsc : HasCompactSupport (fun u : ℝ => K / Real.sqrt Λ * g (K*u)) := hgsc.mul_left
  have hw : Integrable (fun u : ℝ => K / Real.sqrt Λ * g (K*u)) := hwc.integrable_of_hasCompactSupport hwsc
  have hshift : Integrable (fun u : ℝ => (K / Real.sqrt Λ * g (K*u))*χ (x+u)) :=
    (hwc.mul (hχcont.comp (continuous_const.add continuous_id))).integrable_of_hasCompactSupport hwsc.mul_right
  have hfirst : Integrable (fun u : ℝ => |u| * (K / Real.sqrt Λ * g (K*u))) :=
    (continuous_abs.mul hwc).integrable_of_hasCompactSupport hwsc.mul_left
  exact scaled_density_cutoff_cancellation g χ K Λ B x hK hΛ hg hmass hsquare hlip hw hshift hfirst

#print axioms smooth_scaled_density_cutoff_cancellation
end PrimeShifts
