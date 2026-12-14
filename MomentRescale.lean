module
public import MomentDensityScaling
@[expose] public section
namespace PrimeShifts
open MeasureTheory

/-- Exact integral identities for the L²-normalized dilation used to
construct the manuscript's cancellation density. -/
theorem normalized_test_function_rescale (g₀ : ℝ → ℝ) (d : ℝ) (hd : 0 < d) :
    let g := fun u : ℝ => (Real.sqrt d)⁻¹ * g₀ (u/d)
    (∫ u, g u) = Real.sqrt d * ∫ u, g₀ u ∧
    (∫ u, (g u)^2) = ∫ u, (g₀ u)^2 ∧
    (∫ u, u * (g u)^2) = d * ∫ u, u * (g₀ u)^2 := by
  dsimp only
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  have hs2 : (Real.sqrt d)^2 = d := Real.sq_sqrt hd.le
  have hi (f : ℝ → ℝ) : (∫ u, f (u/d)) = d * ∫ u, f u := by
    simpa only [abs_of_pos hd, smul_eq_mul] using Measure.integral_comp_div f d
  constructor
  · rw [integral_const_mul, hi]
    field_simp
    rw [hs2]
  constructor
  · have heq : (fun u : ℝ => ((Real.sqrt d)⁻¹ * g₀ (u/d))^2) =
        (fun u => ((Real.sqrt d)⁻¹)^2 * (g₀ (u/d))^2) := by ext u; ring
    have hscale := hi (fun u => (g₀ u)^2)
    rw [heq, integral_const_mul, hscale]
    field_simp
    rw [hs2]
  · have heq : (fun u : ℝ => u * ((Real.sqrt d)⁻¹ * g₀ (u/d))^2) =
        (fun u => ((Real.sqrt d)⁻¹)^2 * d * ((u/d) * (g₀ (u/d))^2)) := by
      ext u
      field_simp
    have hscale := hi (fun u => u * (g₀ u)^2)
    rw [heq, integral_const_mul, hscale]
    field_simp
    rw [hs2]

/-- A normalized prototype with a small moment-to-mass ratio yields the
three integral requirements for g after the manuscript's dilation. -/
theorem test_function_rescale_to_target (g₀ : ℝ → ℝ) (Λ β : ℝ)
    (hΛ : 0 < Λ) (hI : 0 < ∫ u, g₀ u) (hsquare : ∫ u, (g₀ u)^2 = 1)
    (hsmall : (Λ / (∫ u, g₀ u)^2) * (∫ u, u * (g₀ u)^2) < β/2) :
    let d := Λ / (∫ u, g₀ u)^2
    let g := fun u : ℝ => (Real.sqrt d)⁻¹ * g₀ (u/d)
    (∫ u, g u) = Real.sqrt Λ ∧
    (∫ u, (g u)^2) = 1 ∧
    (∫ u, u * (g u)^2) < β/2 := by
  dsimp only
  let I : ℝ := ∫ u, g₀ u
  let d : ℝ := Λ / I^2
  have hd : 0 < d := div_pos hΛ (sq_pos_of_pos hI)
  have hroot : Real.sqrt d * I = Real.sqrt Λ := by
    dsimp [d]
    rw [Real.sqrt_div hΛ.le, Real.sqrt_sq (le_of_lt hI)]
    field_simp
    rfl
  obtain ⟨hm,h2,h1⟩ := normalized_test_function_rescale g₀ d hd
  refine ⟨?_,?_,?_⟩
  · rw [hm]; exact hroot
  · rw [h2]; exact hsquare
  · rw [h1]; exact hsmall

#print axioms test_function_rescale_to_target
#print axioms normalized_test_function_rescale
end PrimeShifts
