module
public import MomentRescale
@[expose] public section
namespace PrimeShifts
open MeasureTheory
open scoped ContDiff

/-- L²-normalized dilation preserves smoothness, compact support,
nonnegativity and a positive distance of the support from zero. -/
theorem normalized_test_function_rescale_regular (g₀ : ℝ → ℝ) (d r : ℝ)
    (hd : 0 < d) (hr : 0 < r)
    (hsmooth : ContDiff ℝ ∞ g₀) (hcompact : HasCompactSupport g₀)
    (hnonneg : ∀ u, 0 ≤ g₀ u) (hvanish : ∀ u, u < r → g₀ u = 0) :
    let g := fun u : ℝ => (Real.sqrt d)⁻¹ * g₀ (u/d)
    ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ (∀ u, 0 ≤ g u) ∧
      (0 < d*r ∧ ∀ u, u < d*r → g u = 0) := by
  dsimp only
  have hs : 0 ≤ (Real.sqrt d)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg d)
  have hcomp : HasCompactSupport (fun u : ℝ => g₀ (u/d)) := by
    have hh := hcompact.comp_smul (inv_ne_zero (ne_of_gt hd))
    simpa only [smul_eq_mul, div_eq_inv_mul] using hh
  refine ⟨?_, hcomp.mul_left, ?_, mul_pos hd hr, ?_⟩
  · exact contDiff_const.mul (hsmooth.comp (contDiff_id.div_const d))
  · intro u
    exact mul_nonneg hs (hnonneg _)
  · intro u hu
    have hlt : u/d < r := (div_lt_iff₀ hd).2 (by nlinarith)
    rw [hvanish _ hlt, mul_zero]

/-- A smooth positive-support prototype with the required ratio gives an
actual smooth compactly supported cancellation function with all three
integral conditions. -/
theorem cancellation_function_from_prototype (g₀ : ℝ → ℝ) (Λ β r : ℝ)
    (hΛ : 0 < Λ) (hr : 0 < r)
    (hsmooth : ContDiff ℝ ∞ g₀) (hcompact : HasCompactSupport g₀)
    (hnonneg : ∀ u, 0 ≤ g₀ u) (hvanish : ∀ u, u < r → g₀ u = 0)
    (hI : 0 < ∫ u, g₀ u) (hsquare : ∫ u, (g₀ u)^2 = 1)
    (hsmall : (Λ / (∫ u, g₀ u)^2) * (∫ u, u * (g₀ u)^2) < β/2) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ u, 0 ≤ g u) ∧ (∃ r' : ℝ, 0 < r' ∧ ∀ u, u < r' → g u = 0) ∧
      (∫ u, g u) = Real.sqrt Λ ∧ (∫ u, (g u)^2) = 1 ∧
      (∫ u, u * (g u)^2) < β/2 := by
  let d := Λ / (∫ u, g₀ u)^2
  have hd : 0 < d := div_pos hΛ (sq_pos_of_pos hI)
  let g := fun u : ℝ => (Real.sqrt d)⁻¹ * g₀ (u/d)
  have hregular := normalized_test_function_rescale_regular g₀ d r hd hr hsmooth hcompact hnonneg hvanish
  have hint := test_function_rescale_to_target g₀ Λ β hΛ hI hsquare hsmall
  exact ⟨g,hregular.1,hregular.2.1,hregular.2.2.1,⟨d*r,hregular.2.2.2⟩,hint⟩

#print axioms cancellation_function_from_prototype
#print axioms normalized_test_function_rescale_regular
end PrimeShifts
