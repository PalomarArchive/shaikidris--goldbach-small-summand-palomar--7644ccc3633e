module
public import EulerProductUniform
@[expose] public section

namespace PrimeShifts
open Finset

/-- The quadratic remainder after the constant and first-order terms of a
finite product. The product majorant is valid uniformly in the factors. -/
theorem norm_prod_one_add_sub_linear {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (z : ι → ℂ) :
    ‖(∏ i ∈ S, (1 + z i)) - 1 - ∑ i ∈ S, z i‖ ≤
      (∑ i ∈ S, ‖z i‖)^2 * ∏ i ∈ S, (1 + ‖z i‖) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha, sum_insert ha, sum_insert ha, prod_insert ha]
    let P : ℝ := ∏ i ∈ S, (1 + ‖z i‖)
    let T : ℝ := ∑ i ∈ S, ‖z i‖
    let R : ℂ := (∏ i ∈ S, (1 + z i)) - 1 - ∑ i ∈ S, z i
    have hT : 0 ≤ T := sum_nonneg (fun _ _ => norm_nonneg _)
    have hP : 0 ≤ P := prod_nonneg (fun _ _ => by positivity)
    have hz : 0 ≤ ‖z a‖ := norm_nonneg _
    have hcmp := norm_prod_sub_prod_le S (fun i => 1 + z i) (fun _ => 1)
    have hdiff : ‖(∏ i ∈ S, (1 + z i)) - 1‖ ≤ T * P := by
      simpa only [prod_const_one, add_sub_cancel_left, sub_self, norm_zero, add_zero] using hcmp
    have hR : ‖R‖ ≤ T ^ 2 * P := ih
    have hid :
        (1 + z a) * (∏ i ∈ S, (1 + z i)) - 1 -
          (z a + ∑ i ∈ S, z i) =
        R + z a * ((∏ i ∈ S, (1 + z i)) - 1) := by dsimp [R]; ring
    rw [hid]
    calc
      _ ≤ ‖R‖ + ‖z a * ((∏ i ∈ S, (1 + z i)) - 1)‖ := norm_add_le _ _
      _ = ‖R‖ + ‖z a‖ * ‖(∏ i ∈ S, (1 + z i)) - 1‖ := by rw [norm_mul]
      _ ≤ T ^ 2 * P + ‖z a‖ * (T * P) :=
        add_le_add hR (mul_le_mul_of_nonneg_left hdiff hz)
      _ ≤ (‖z a‖ + T)^2 * ((1 + ‖z a‖) * P) := by
        have hleft : T ^ 2 + ‖z a‖ * T ≤
            (‖z a‖ + T)^2 * (1 + ‖z a‖) := by
          have hsq : 0 ≤ (‖z a‖ + T)^2 := sq_nonneg _
          nlinarith [mul_nonneg hsq hz]
        have hm := mul_le_mul_of_nonneg_right hleft hP
        nlinarith


/-- A uniform quadratic bound when each factor is of size at most
`1/q`. The explicit constant depends only on the number of factors. -/
theorem norm_prod_one_add_sub_linear_uniform
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (z : ι → ℂ) (q : ℝ)
    (hq : 1 ≤ q) (hz : ∀ i ∈ S, ‖z i‖ ≤ 1) :
    ‖(∏ i ∈ S, (1 + z i / (q : ℂ))) - 1 -
      ∑ i ∈ S, z i / (q : ℂ)‖ ≤
      ((S.card : ℝ)^2 * (2 : ℝ)^S.card) / q^2 := by
  have hq0 : 0 < q := by linarith
  let a := fun i => z i / (q : ℂ)
  let T : ℝ := ∑ i ∈ S, ‖a i‖
  let P : ℝ := ∏ i ∈ S, (1 + ‖a i‖)
  have hnorm (i : ι) (hi : i ∈ S) : ‖a i‖ ≤ 1 / q := by
    dsimp [a]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
    exact div_le_div_of_nonneg_right (hz i hi) hq0.le
  have hT : T ≤ (S.card : ℝ) / q := by
    calc
      T ≤ ∑ _i ∈ S, 1 / q := sum_le_sum hnorm
      _ = _ := by simp; ring
  have hP : P ≤ (2 : ℝ)^S.card := by
    calc
      P ≤ ∏ _i ∈ S, (2 : ℝ) := by
        apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
        intro i hi
        have hh : 1 / q ≤ 1 := (div_le_one hq0).2 hq
        linarith [hnorm i hi]
      _ = _ := by simp
  have hT0 : 0 ≤ T := sum_nonneg (fun _ _ => norm_nonneg _)
  have hP0 : 0 ≤ P := prod_nonneg (fun _ _ => by positivity)
  have hsq : T^2 ≤ ((S.card : ℝ) / q)^2 :=
    pow_le_pow_left₀ hT0 hT 2
  have hbound := mul_le_mul hsq hP hP0 (sq_nonneg _)
  calc
    _ ≤ T^2 * P := norm_prod_one_add_sub_linear S a
    _ ≤ ((S.card : ℝ) / q)^2 * (2 : ℝ)^S.card := hbound
    _ = _ := by ring

#print axioms norm_prod_one_add_sub_linear_uniform
#print axioms norm_prod_one_add_sub_linear
end PrimeShifts
