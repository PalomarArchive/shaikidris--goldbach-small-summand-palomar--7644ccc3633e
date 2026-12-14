module
public import EulerFrequencyVariation
@[expose] public section

namespace PrimeShifts
open Finset

/-- The exact prime-source factor varies by O(ε/q), with no assumption on
its zero set and no restriction on the residue collision pattern. -/
theorem primeSourceFamily_lipschitz (m : ℕ) (T : Finset (Finset (Fin m)))
    (z w : Fin m → ℂ) (q ε : ℝ) (hq : 2 ≤ q) (hε : 0 ≤ ε)
    (hz : ∀ i, ‖z i‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hzw : ∀ i, ‖z i - w i‖ ≤ ε) :
    ‖primeSourceFamily T z q - primeSourceFamily T w q‖ ≤
      2 * T.card * m * ε / q := by
  let Az : ℂ := ∑ U ∈ T, (-1 : ℂ)^U.card * ∏ i ∈ U, z i
  let Aw : ℂ := ∑ U ∈ T, (-1 : ℂ)^U.card * ∏ i ∈ U, w i
  have hA : ‖Az - Aw‖ ≤ T.card * m * ε :=
    signedSubsetSum_lipschitz m T z w ε hε hz hw hzw
  have hq0 : 0 < q := by linarith
  have hqm : 0 < q - 1 := by linarith
  have hratio : 1 / (q - 1) ≤ 2 / q := by
    apply (div_le_div_iff₀ hqm hq0).2
    linarith
  have hden : ‖(q : ℂ) - 1‖ = q - 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hqm]
  change ‖(1 + Az / ((q : ℂ) - 1)) - (1 + Aw / ((q : ℂ) - 1))‖ ≤ _
  rw [add_sub_add_left_eq_sub, ← sub_div, norm_div, hden]
  calc
    _ ≤ ((T.card : ℝ) * m * ε) / (q - 1) := div_le_div_of_nonneg_right hA hqm.le
    _ = ((T.card : ℝ) * m * ε) * (1 / (q - 1)) := by ring
    _ ≤ ((T.card : ℝ) * m * ε) * (2 / q) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by ring

#print axioms primeSourceFamily_lipschitz
end PrimeShifts
