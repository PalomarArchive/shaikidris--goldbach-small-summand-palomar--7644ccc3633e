module
public import EulerRemainderVariation
@[expose] public section

namespace PrimeShifts
open Finset

/-- A repeated-coordinate monomial varies by at most m times the largest
coordinate perturbation on the unit polydisc. -/
theorem subsetMonomial_lipschitz (m : ℕ) (U : Finset (Fin m))
    (z w : Fin m → ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (hz : ∀ i, ‖z i‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hzw : ∀ i, ‖z i - w i‖ ≤ ε) :
    ‖(∏ i ∈ U, z i) - ∏ i ∈ U, w i‖ ≤ m * ε := by
  have h := unit_product_lipschitz U z w ε hε (fun i _ => hz i)
    (fun i _ => hw i) (fun i _ => hzw i)
  have hn : U.card ≤ m := by simpa only [Fintype.card_fin] using U.card_le_univ
  have hc : (U.card : ℝ) ≤ m := by exact_mod_cast hn
  exact h.trans (mul_le_mul_of_nonneg_right hc hε)

/-- The signed sum over any subset family is Lipschitz uniformly in its
choice, including arbitrary residue collisions. -/
theorem signedSubsetSum_lipschitz (m : ℕ) (T : Finset (Finset (Fin m)))
    (z w : Fin m → ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (hz : ∀ i, ‖z i‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hzw : ∀ i, ‖z i - w i‖ ≤ ε) :
    ‖(∑ U ∈ T, (-1 : ℂ)^U.card * ∏ i ∈ U, z i) -
      (∑ U ∈ T, (-1 : ℂ)^U.card * ∏ i ∈ U, w i)‖ ≤ T.card * m * ε := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ U ∈ T, ‖(-1 : ℂ)^U.card * (∏ i ∈ U, z i) -
        (-1 : ℂ)^U.card * (∏ i ∈ U, w i)‖ := norm_sum_le _ _
    _ ≤ ∑ _U ∈ T, ((m : ℝ) * ε) := by
      apply Finset.sum_le_sum
      intro U hU
      rw [← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact subsetMonomial_lipschitz m U z w ε hε hz hw hzw
    _ = _ := by simp; ring

#print axioms subsetMonomial_lipschitz
#print axioms signedSubsetSum_lipschitz
end PrimeShifts
