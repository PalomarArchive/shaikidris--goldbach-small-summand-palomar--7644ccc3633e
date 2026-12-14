module
public import MomentShiftAverage
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
@[expose] public section
namespace PrimeShifts
open MeasureTheory

/-- The manuscript's scaled density has unit mass, the asserted L²
mass, and first absolute moment of order 1/K. -/
theorem scaled_cancellation_density (g : ℝ → ℝ) (K Λ : ℝ)
    (hK : 0 < K) (hΛ : 0 < Λ)
    (hmass : ∫ u, g u = Real.sqrt Λ) (hsquare : ∫ u, (g u)^2 = 1) :
    let w := fun u : ℝ => K / Real.sqrt Λ * g (K*u)
    (∫ u, w u) = 1 ∧
    (∫ u, (w u)^2) = K/Λ ∧
    (∫ u, |u| * w u) = (1 / (K*Real.sqrt Λ)) * ∫ u, |u| * g u := by
  dsimp only
  have hs : 0 < Real.sqrt Λ := Real.sqrt_pos.2 hΛ
  have hs2 : (Real.sqrt Λ)^2 = Λ := Real.sq_sqrt hΛ.le
  have hi (f : ℝ → ℝ) : (∫ u, f (K*u)) = K⁻¹ * ∫ u, f u := by
    simpa only [abs_of_pos (inv_pos.mpr hK), smul_eq_mul] using Measure.integral_comp_mul_left f K
  constructor
  · calc
      (∫ u, K / Real.sqrt Λ * g (K*u)) = (K / Real.sqrt Λ) * (∫ u, g (K*u)) := integral_const_mul _ _
      _ = 1 := by rw [hi, hmass]; field_simp
  constructor
  · have heq : (fun u : ℝ => (K / Real.sqrt Λ * g (K*u))^2) =
        (fun u => (K / Real.sqrt Λ)^2 * (g (K*u))^2) := by ext u; ring
    have hscale := hi (fun u => (g u)^2)
    rw [heq, integral_const_mul, hscale, hsquare]
    field_simp
    nlinarith
  · have heq : (fun u : ℝ => |u| * (K / Real.sqrt Λ * g (K*u))) =
        (fun u => (1 / Real.sqrt Λ) * (|K*u| * g (K*u))) := by
      ext u
      rw [abs_mul, abs_of_pos hK]
      field_simp
    have hscale := hi (fun u => |u| * g u)
    rw [heq, integral_const_mul, hscale]
    field_simp

#print axioms scaled_cancellation_density
end PrimeShifts
