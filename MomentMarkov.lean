module
public import MomentProductMean
@[expose] public section
namespace PrimeShifts
open MeasureTheory Finset
open scoped ContDiff

/-- Weighted Markov comparison used for the lower bound in (A.7).
The coordinate sum need only be nonnegative where the density is nonzero. -/
theorem weighted_cutoff_L2_lower {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (p s c : α → ℝ) (β : ℝ) (hβ : 0 < β)
    (hp : ∀ x, 0 ≤ p x) (hs : ∀ x, p x ≠ 0 → 0 ≤ s x)
    (hc : ∀ x, 0 ≤ c x ∧ c x ≤ 1)
    (hone : ∀ x, |s x| ≤ β → c x = 1)
    (hpi : Integrable p μ) (hfi : Integrable (fun x => (c x)^2*p x) μ)
    (hsi : Integrable (fun x => s x*p x) μ)
    (hmoment : (∫ x, s x*p x ∂μ) ≤ β/2 * ∫ x, p x ∂μ) :
    (∫ x, p x ∂μ)/2 ≤ ∫ x, (c x)^2*p x ∂μ := by
  have hpoint : ∀ x, β*(p x - (c x)^2*p x) ≤ s x*p x := by
    intro x
    by_cases hz : p x = 0
    · simp [hz]
    · have hsp := hs x hz
      have hcc := hc x
      by_cases hsmall : s x ≤ β
      · have hce : c x = 1 := hone x (by rw [abs_of_nonneg hsp]; exact hsmall)
        rw [hce]
        nlinarith [mul_nonneg hsp (hp x)]
      · have hlarge : β < s x := lt_of_not_ge hsmall
        have hcs : (c x)^2 ≤ 1 := by nlinarith
        have hprod := mul_le_mul_of_nonneg_right (le_of_lt hlarge) (hp x)
        have hnonneg : 0 ≤ β * ((c x)^2 * p x) :=
          mul_nonneg hβ.le (mul_nonneg (sq_nonneg _) (hp x))
        nlinarith
  have hm := integral_mono ((hpi.sub hfi).const_mul β) hsi hpoint
  have heq : (∫ x, β*(p x - (c x)^2*p x) ∂μ) =
      β * ((∫ x, p x ∂μ) - ∫ x, (c x)^2*p x ∂μ) := by
    rw [integral_const_mul, integral_sub hpi hfi]
  change (∫ x, β*(p x - (c x)^2*p x) ∂μ) ≤ _ at hm
  rw [heq] at hm
  nlinarith

/-- Integrability of the coordinate sum times the product density. -/
theorem squared_density_sum_integrable (j : ℕ) (w : ℝ → ℝ)
    (h0 : Integrable (fun u => (w u)^2)) (h1 : Integrable (fun u => u*(w u)^2)) :
    Integrable (fun t : Fin j → ℝ => (∑ i, t i) * ∏ i, (w (t i))^2) := by
  classical
  have hi (k : Fin j) : Integrable (fun t : Fin j → ℝ => t k * ∏ i, (w (t i))^2) := by
    let f : Fin j → ℝ → ℝ := fun i u => if i=k then u*(w u)^2 else (w u)^2
    have hfi : Integrable (fun t : Fin j → ℝ => ∏ i, f i (t i)) := by
      apply Integrable.fintype_prod
      intro i
      by_cases h : i=k <;> simp [f,h,h0,h1]
    convert hfi using 1
    ext t
    dsimp [f]
    calc
      _ = (∏ i : Fin j, (if i=k then t i else 1)) * ∏ i, (w (t i))^2 := by
        rw [Finset.prod_ite_eq']; simp
      _ = ∏ i : Fin j, (if i=k then t i*(w (t i))^2 else (w (t i))^2) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i hi
        split_ifs <;> simp
  have heq : (fun t : Fin j → ℝ => (∑ i, t i) * ∏ i, (w (t i))^2) =
      (fun t => ∑ i, t i * ∏ a, (w (t a))^2) := by
    ext t
    rw [Finset.sum_mul]
  rw [heq]
  exact integrable_finsetSum _ (fun i _ => hi i)

#print axioms squared_density_sum_integrable
#print axioms weighted_cutoff_L2_lower
end PrimeShifts
