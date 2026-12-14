module
public import MomentPrototypeRatio
@[expose] public section
namespace PrimeShifts
open MeasureTheory
open scoped ContDiff

/-- The smooth cancellation function required by the manuscript exists
for every positive Λ and β, without an assumed prototype. -/
theorem exists_cancellation_function (Λ β : ℝ) (hΛ : 0 < Λ) (hβ : 0 < β) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ u, 0 ≤ g u) ∧ (∃ r : ℝ, 0 < r ∧ ∀ u, u < r → g u = 0) ∧
      (∫ u, g u) = Real.sqrt Λ ∧ (∫ u, (g u)^2) = 1 ∧
      (∫ u, u * (g u)^2) < β/2 := by
  classical
  obtain ⟨f,hf,hcomp,hnn,hvanish,hI,hratio⟩ := smooth_reciprocal_prototype_small_ratio Λ β hΛ hβ
  have hsqcomp : HasCompactSupport (fun u : ℝ => (f u)^2) := by
    have hh : HasCompactSupport (fun u : ℝ => f u * f u) := hcomp.mul_right
    simpa only [pow_two] using hh
  have hsqcont : Continuous (fun u : ℝ => (f u)^2) := hf.continuous.pow 2
  have hsqint : Integrable (fun u : ℝ => (f u)^2) := hsqcont.integrable_of_hasCompactSupport hsqcomp
  have hne : ∃ u, f u ≠ 0 := by
    by_contra hn
    push Not at hn
    have hzero : f = 0 := funext hn
    rw [hzero] at hI
    simp at hI
  obtain ⟨u,hu⟩ := hne
  have hQ : 0 < ∫ u, (f u)^2 :=
    integral_pos_of_integrable_nonneg_nonzero hsqcont hsqint (fun u => sq_nonneg _) (pow_ne_zero 2 hu)
  let q : ℝ := Real.sqrt (∫ u, (f u)^2)
  have hq : 0 < q := Real.sqrt_pos.2 hQ
  have hq2 : q^2 = ∫ u, (f u)^2 := Real.sq_sqrt hQ.le
  let f₀ := fun u : ℝ => q⁻¹ * f u
  have hf₀ : ContDiff ℝ ∞ f₀ := contDiff_const.mul hf
  have hc₀ : HasCompactSupport f₀ := hcomp.mul_left
  have hnn₀ : ∀ u, 0 ≤ f₀ u := fun u => mul_nonneg (inv_nonneg.mpr hq.le) (hnn u)
  have hv₀ : ∀ u, u < 1 → f₀ u = 0 := by
    intro u hu
    simp [f₀,hvanish u hu]
  have hI₀eq : (∫ u, f₀ u) = q⁻¹ * ∫ u, f u := integral_const_mul _ _
  have hI₀ : 0 < ∫ u, f₀ u := by rw [hI₀eq]; positivity
  have hsq₀ : (∫ u, (f₀ u)^2) = 1 := by
    have heq : (fun u : ℝ => (f₀ u)^2) = (fun u => q⁻¹^2 * (f u)^2) := by ext u; dsimp [f₀]; ring
    rw [heq, integral_const_mul, ← hq2]
    field_simp
  have hm₀ : (∫ u, u*(f₀ u)^2) = q⁻¹^2 * ∫ u, u*(f u)^2 := by
    have heq : (fun u : ℝ => u*(f₀ u)^2) = (fun u => q⁻¹^2 * (u*(f u)^2)) := by ext u; dsimp [f₀]; ring
    rw [heq, integral_const_mul]
  have hsmall : (Λ / (∫ u, f₀ u)^2) * (∫ u, u * (f₀ u)^2) < β/2 := by
    rw [hI₀eq, hm₀]
    have hi : (∫ u, f u) ≠ 0 := ne_of_gt hI
    have hqne : q ≠ 0 := ne_of_gt hq
    have heq : Λ / (q⁻¹ * ∫ u, f u)^2 * (q⁻¹^2 * ∫ u, u*(f u)^2) =
        (Λ * ∫ u, u*(f u)^2) / (∫ u, f u)^2 := by
      field_simp
    rw [heq]
    exact (div_lt_iff₀ (sq_pos_of_pos hI)).2 hratio
  exact cancellation_function_from_prototype f₀ Λ β 1 hΛ (by norm_num) hf₀ hc₀ hnn₀ hv₀ hI₀ hsq₀ hsmall

#print axioms exists_cancellation_function
end PrimeShifts
