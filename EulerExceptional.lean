module
public import EulerPaperDiscriminant
@[expose] public section

namespace PrimeShifts
open Finset

/-- A local factor and its reciprocal are both exponentially controlled.
The reciprocal estimate remains valid for all complex values in the unit disk. -/
theorem localFactor_and_inverse_exp (z : ℂ) (q : ℝ) (hq : 2 ≤ q) (hz : ‖z‖ ≤ 1) :
    ‖1 - z / (q : ℂ)‖ ≤ Real.exp (2 / q) ∧
    ‖(1 - z / (q : ℂ))⁻¹‖ ≤ Real.exp (2 / q) := by
  have hqpos : 0 < q := by linarith
  have hqnorm : ‖(q : ℂ)‖ = q := by simp [Real.norm_eq_abs, abs_of_pos hqpos]
  have hr : ‖z / (q : ℂ)‖ ≤ 1 / q := by
    rw [norm_div, hqnorm]
    exact div_le_div_of_nonneg_right hz hqpos.le
  have hrnonneg : 0 ≤ 1 / q := by positivity
  have hhalf : 1 / q ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ hqpos).2
    linarith
  have hlt : 0 < 1 - 1 / q := by linarith
  have htwo : 2 / q = 2 * (1 / q) := by ring
  have hu : ‖1 - z / (q : ℂ)‖ ≤ 1 + 1 / q := by
    have ht := norm_sub_le (1 : ℂ) (z / (q : ℂ))
    simp only [norm_one] at ht
    linarith
  have hl : 1 - 1 / q ≤ ‖1 - z / (q : ℂ)‖ := by
    have ht := norm_sub_norm_le (1 : ℂ) (z / (q : ℂ))
    simp only [norm_one] at ht
    linarith
  have he : 1 + 2 / q ≤ Real.exp (2 / q) := by
    simpa [add_comm] using Real.add_one_le_exp (2 / q)
  constructor
  · exact hu.trans ((by rw [htwo]; linarith : 1 + 1 / q ≤ 1 + 2 / q).trans he)
  · rw [norm_inv]
    have hd : (1 - 1 / q)⁻¹ ≤ 1 + 2 / q := by
      apply (inv_le_iff_one_le_mul₀' hlt).2
      rw [htwo]
      have hx := mul_nonneg hrnonneg (show 0 ≤ 1 - 2 * (1 / q) by linarith)
      nlinarith
    have hn : 0 < ‖1 - z / (q : ℂ)‖ := hlt.trans_le hl
    exact (inv_le_inv₀ hn hlt).2 hl |>.trans (hd.trans he)

/-- A product of uniformly controlled complex factors has an exponential
bound in the number of factors. -/
theorem norm_prod_le_exp_card {ι : Type*} (S : Finset ι) (f : ι → ℂ) (a : ℝ)
    (hf : ∀ i ∈ S, ‖f i‖ ≤ Real.exp a) :
    ‖∏ i ∈ S, f i‖ ≤ Real.exp (S.card * a) := by
  rw [Complex.norm_prod]
  calc
    _ ≤ ∏ _i ∈ S, Real.exp a := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      exact hf
    _ = (Real.exp a)^S.card := by simp
    _ = Real.exp (S.card * a) := by rw [Real.exp_nat_mul]

/-- Products of local factors and their inverses are controlled with a
constant depending only on the number of factors. -/
theorem localProduct_and_inverse_exp {ι : Type*} (S : Finset ι) (z : ι → ℂ)
    (q : ℝ) (hq : 2 ≤ q) (hz : ∀ i ∈ S, ‖z i‖ ≤ 1) :
    ‖∏ i ∈ S, (1 - z i / (q : ℂ))‖ ≤ Real.exp (S.card * (2 / q)) ∧
    ‖(∏ i ∈ S, (1 - z i / (q : ℂ)))⁻¹‖ ≤ Real.exp (S.card * (2 / q)) := by
  constructor
  · apply norm_prod_le_exp_card
    intro i hi
    exact (localFactor_and_inverse_exp (z i) q hq (hz i hi)).1
  · rw [← Finset.prod_inv_distrib]
    apply norm_prod_le_exp_card
    intro i hi
    exact (localFactor_and_inverse_exp (z i) q hq (hz i hi)).2

#print axioms norm_prod_le_exp_card
#print axioms localProduct_and_inverse_exp
#print axioms localFactor_and_inverse_exp
end PrimeShifts
