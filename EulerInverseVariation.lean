module
public import EulerSourceVariation
@[expose] public section

namespace PrimeShifts
open Finset

/-- Comparison-product inverses have a uniform constant depending only on
the number of factors. -/
theorem comparison_product_inverse_uniform {ι : Type*}
    (S : Finset ι) (z : ι → ℂ) (q : ℝ) (hq : 2 ≤ q)
    (hz : ∀ i ∈ S, ‖z i‖ ≤ 1) :
    ‖(∏ i ∈ S, (1 - z i / (q : ℂ)))⁻¹‖ ≤ Real.exp (2 * S.card) := by
  have hb := (localProduct_and_inverse_exp S z q hq hz).2
  apply hb.trans
  apply Real.exp_le_exp.mpr
  have hq0 : 0 < q := by linarith
  have ht : 2 / q ≤ 2 := (div_le_iff₀ hq0).2 (by linarith)
  have hc : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hh := mul_le_mul_of_nonneg_left ht hc
  nlinarith

/-- The inverse comparison product varies by O(ε/q), uniformly for q≥2. -/
theorem comparison_product_inverse_lipschitz {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (z w : ι → ℂ) (q ε : ℝ) (hq : 2 ≤ q) (hε : 0 ≤ ε)
    (hz : ∀ i ∈ S, ‖z i‖ ≤ 1) (hw : ∀ i ∈ S, ‖w i‖ ≤ 1)
    (hzw : ∀ i ∈ S, ‖z i - w i‖ ≤ ε) :
    ‖(∏ i ∈ S, (1 - z i / (q : ℂ)))⁻¹ -
      (∏ i ∈ S, (1 - w i / (q : ℂ)))⁻¹‖ ≤
      ((S.card : ℝ) * (3 : ℝ)^S.card * (Real.exp (2 * S.card))^2) * ε / q := by
  let Nz : ℂ := ∏ i ∈ S, (1 - z i / (q : ℂ))
  let Nw : ℂ := ∏ i ∈ S, (1 - w i / (q : ℂ))
  let K := Real.exp (2 * S.card)
  let C := (S.card : ℝ) * (3 : ℝ)^S.card
  have hNz : Nz ≠ 0 := localFactor_product_ne_zero S z q hq hz
  have hNw : Nw ≠ 0 := localFactor_product_ne_zero S w q hq hw
  have hIz : ‖Nz⁻¹‖ ≤ K := comparison_product_inverse_uniform S z q hq hz
  have hIw : ‖Nw⁻¹‖ ≤ K := comparison_product_inverse_uniform S w q hq hw
  have hN : ‖Nz - Nw‖ ≤ C * ε / q :=
    comparison_product_lipschitz S z w q ε (by linarith) hε hz hw hzw
  have hK : 0 ≤ K := (Real.exp_pos _).le
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hq0 : 0 ≤ q := by linarith
  rw [inverse_variation_bound Nz Nw hNz hNw]
  calc
    _ ≤ (C * ε / q) * K * K := by gcongr
    _ = _ := by dsimp [K, C]; ring

#print axioms comparison_product_inverse_uniform
#print axioms comparison_product_inverse_lipschitz
end PrimeShifts
