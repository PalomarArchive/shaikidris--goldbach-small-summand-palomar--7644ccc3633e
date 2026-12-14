module
public import MomentDeletionIntegrable
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory
open scoped ContDiff

/-- The first moment of w_K² is J/Λ, where J is the first moment of g². -/
theorem scaled_density_squared_first_moment (g : ℝ → ℝ) (K Λ : ℝ)
    (hK : 0 < K) (hΛ : 0 < Λ) :
    (∫ u : ℝ, u * (K / Real.sqrt Λ * g (K*u))^2) =
      (∫ u : ℝ, u * (g u)^2) / Λ := by
  have hs : 0 < Real.sqrt Λ := Real.sqrt_pos.2 hΛ
  have hs2 : (Real.sqrt Λ)^2 = Λ := Real.sq_sqrt hΛ.le
  have heq : (fun u : ℝ => u * (K / Real.sqrt Λ * g (K*u))^2) =
      (fun u => (K/(Real.sqrt Λ)^2) * ((K*u) * (g (K*u))^2)) := by
    ext u
    ring
  have hi := Measure.integral_comp_mul_left (fun u : ℝ => u*(g u)^2) K
  rw [heq, integral_const_mul, hi, abs_of_pos (inv_pos.mpr hK)]
  simp only [smul_eq_mul]
  field_simp
  rw [hs2]
  ring

/-- A finite product of nonnegative squared densities has exactly the
expected product L² mass. -/
theorem squared_density_product_mass (j : ℕ) (w : ℝ → ℝ) :
    (∫ t : Fin j → ℝ, ∏ i, (w (t i))^2) = (∫ u, (w u)^2)^j := by
  simpa using (integral_fintype_prod_volume_eq_pow (ι := Fin j) (fun u : ℝ => (w u)^2))

#print axioms scaled_density_squared_first_moment
#print axioms squared_density_product_mass
end PrimeShifts
