module
public import EulerNumeratorIdentity
@[expose] public section

namespace PrimeShifts
open Finset

/-- A product of comparison factors varies by O(ε/q), uniformly on the
unit polydisc. -/
theorem comparison_product_lipschitz {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (z w : ι → ℂ) (q ε : ℝ) (hq : 1 ≤ q) (hε : 0 ≤ ε)
    (hz : ∀ i ∈ S, ‖z i‖ ≤ 1) (hw : ∀ i ∈ S, ‖w i‖ ≤ 1)
    (hzw : ∀ i ∈ S, ‖z i - w i‖ ≤ ε) :
    ‖(∏ i ∈ S, (1 - z i / (q : ℂ))) - ∏ i ∈ S, (1 - w i / (q : ℂ))‖ ≤
      (S.card : ℝ) * (3 : ℝ)^S.card * ε / q := by
  let f := fun i => 1 - z i / (q : ℂ)
  let g := fun i => 1 - w i / (q : ℂ)
  have hq0 : 0 < q := by linarith
  have hqnorm : ‖(q : ℂ)‖ = q := by simp [Real.norm_eq_abs, abs_of_pos hq0]
  have hunit : 1 / q ≤ 1 := (div_le_one hq0).2 hq
  have hdiff (i : ι) (hi : i ∈ S) : ‖f i - g i‖ ≤ ε / q := by
    have heq : f i - g i = -((z i - w i) / (q : ℂ)) := by dsimp [f, g]; ring
    rw [heq, norm_neg, norm_div, hqnorm]
    exact div_le_div_of_nonneg_right (hzw i hi) hq0.le
  have hdev (i : ι) (hi : i ∈ S) :
      1 + ‖f i - 1‖ + ‖g i - 1‖ ≤ 3 := by
    have hf : ‖f i - 1‖ ≤ 1 / q := by
      have heq : f i - 1 = -(z i / (q : ℂ)) := by dsimp [f]; ring
      rw [heq, norm_neg, norm_div, hqnorm]
      exact div_le_div_of_nonneg_right (hz i hi) hq0.le
    have hg : ‖g i - 1‖ ≤ 1 / q := by
      have heq : g i - 1 = -(w i / (q : ℂ)) := by dsimp [g]; ring
      rw [heq, norm_neg, norm_div, hqnorm]
      exact div_le_div_of_nonneg_right (hw i hi) hq0.le
    linarith
  have hsum : (∑ i ∈ S, ‖f i - g i‖) ≤ (S.card : ℝ) * (ε / q) := by
    calc
      _ ≤ ∑ _i ∈ S, ε / q := Finset.sum_le_sum hdiff
      _ = _ := by simp
  have hprod : (∏ i ∈ S, (1 + ‖f i - 1‖ + ‖g i - 1‖)) ≤ (3 : ℝ)^S.card := by
    calc
      _ ≤ ∏ _i ∈ S, (3 : ℝ) := by
        apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
        exact hdev
      _ = _ := by simp
  have hmajor := norm_prod_sub_prod_le S f g
  have hsum0 : 0 ≤ ∑ i ∈ S, ‖f i - g i‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hprod0 : 0 ≤ ∏ i ∈ S, (1 + ‖f i - 1‖ + ‖g i - 1‖) :=
    Finset.prod_nonneg (fun _ _ => by positivity)
  have hfactor0 : 0 ≤ (S.card : ℝ) * (ε / q) := by positivity
  have hbound := mul_le_mul hsum hprod hprod0 hfactor0
  calc
    _ ≤ (∑ i ∈ S, ‖f i - g i‖) *
        ∏ i ∈ S, (1 + ‖f i - 1‖ + ‖g i - 1‖) := hmajor
    _ ≤ ((S.card : ℝ) * (ε / q)) * (3 : ℝ)^S.card := hbound
    _ = _ := by ring

/-- Every comparison product differs from one by O(1/q). -/
theorem comparison_product_sub_one_bound {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (z : ι → ℂ) (q : ℝ) (hq : 1 ≤ q)
    (hz : ∀ i ∈ S, ‖z i‖ ≤ 1) :
    ‖(∏ i ∈ S, (1 - z i / (q : ℂ))) - 1‖ ≤
      (S.card : ℝ) * (3 : ℝ)^S.card / q := by
  have hh := comparison_product_lipschitz S z (fun _ => 0) q 1 hq (by norm_num)
    hz (fun _ _ => by simp) (fun i hi => by simpa using hz i hi)
  simpa using hh

/-- A quotient difference is controlled by numerator variation and inverse
denominator variation. It is valid even if a numerator vanishes. -/
theorem quotient_variation_bound (Wz Ww Nz Nw : ℂ) :
    ‖Wz / Nz - Ww / Nw‖ ≤
      ‖Wz - Ww‖ * ‖Nz⁻¹‖ + ‖Ww‖ * ‖Nz⁻¹ - Nw⁻¹‖ := by
  have hid : Wz / Nz - Ww / Nw =
      (Wz - Ww) * Nz⁻¹ + Ww * (Nz⁻¹ - Nw⁻¹) := by
    simp only [div_eq_mul_inv]
    ring
  rw [hid]
  calc
    _ ≤ ‖(Wz - Ww) * Nz⁻¹‖ + ‖Ww * (Nz⁻¹ - Nw⁻¹)‖ := norm_add_le _ _
    _ = _ := by rw [norm_mul, norm_mul]

/-- The inverse difference reduces to the denominator difference; both
denominators must be nonzero. -/
theorem inverse_variation_bound (Nz Nw : ℂ) (hz : Nz ≠ 0) (hw : Nw ≠ 0) :
    ‖Nz⁻¹ - Nw⁻¹‖ = ‖Nz - Nw‖ * ‖Nz⁻¹‖ * ‖Nw⁻¹‖ := by
  have hid : Nz⁻¹ - Nw⁻¹ = -(Nz - Nw) * Nz⁻¹ * Nw⁻¹ := by
    field_simp
    ring
  rw [hid, norm_mul, norm_mul, norm_neg]

#print axioms comparison_product_sub_one_bound
#print axioms quotient_variation_bound
#print axioms inverse_variation_bound
#print axioms comparison_product_lipschitz
end PrimeShifts
