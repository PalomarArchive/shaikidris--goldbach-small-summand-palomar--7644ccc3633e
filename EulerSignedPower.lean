module
public import EulerShiftPartition
public import EulerActualFactors
@[expose] public section

namespace PrimeShifts
open Finset

/-- The alternating integer exponent in the paper equals the odd/even
numerator/denominator convention used by the local comparison. -/
theorem localComparison_eq_signedProduct {ι : Type*} [DecidableEq ι]
    (T : Finset (Finset ι)) (z : Finset ι → ℂ) (q : ℝ) :
    localComparison (T.filter (fun U => ¬Even U.card))
      (T.filter (fun U => Even U.card)) z q =
      ∏ U ∈ T, (1 - z U / (q : ℂ)) ^ ((-1 : ℤ)^(U.card + 1)) := by
  classical
  have hp (U : Finset ι) :
      (1 - z U / (q : ℂ)) ^ ((-1 : ℤ)^(U.card + 1)) =
      if Even U.card then (1 - z U / (q : ℂ))⁻¹ else (1 - z U / (q : ℂ)) := by
    rw [pow_succ, neg_one_pow_eq_ite]
    split_ifs <;> simp
  simp_rw [hp]
  rw [Finset.prod_ite]
  simp only [localComparison, Finset.prod_inv_distrib, div_eq_mul_inv]
  rw [mul_comm]

/-- Each alternating factor can be written with the manuscript's summed
complex exponent. -/
theorem signedPrimePower_product {ι : Type*} [DecidableEq ι]
    (T : Finset (Finset ι)) (s : ι → ℂ) (q : ℝ) (hq : 0 < q) :
    (∏ U ∈ T, (1 - (∏ i ∈ U, (q : ℂ)^(-s i)) / (q : ℂ)) ^
      ((-1 : ℤ)^(U.card + 1))) =
    ∏ U ∈ T, (1 - (q : ℂ)^(-(1 + ∑ i ∈ U, s i))) ^
      ((-1 : ℤ)^(U.card + 1)) := by
  apply Finset.prod_congr rfl
  intro U hU
  rw [primePower_prod U s q hq]
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hq)
  congr 2
  rw [show -(1 + ∑ i ∈ U, s i) = -(∑ i ∈ U, s i) + (-1 : ℂ) by ring,
      Complex.cpow_add _ _ hq0, Complex.cpow_neg_one]
  ring

/-- Exact identification of the shift-grouped comparison with the product
and signed complex powers displayed in (A.4). -/
theorem localComparison_as_paper_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ι → ℤ) (s : ι → ℂ) (q : ℝ) (hq : 0 < q) :
    localComparison ((shiftSubsetFamily h).filter (fun U => ¬Even U.card))
      ((shiftSubsetFamily h).filter (fun U => Even U.card))
      (fun U => ∏ i ∈ U, (q : ℂ)^(-s i)) q =
    ∏ a ∈ shiftValues h, ∏ U ∈ shiftBlockFamily h a,
      (1 - (q : ℂ)^(-(1 + ∑ i ∈ U, s i))) ^ ((-1 : ℤ)^(U.card + 1)) := by
  rw [localComparison_shiftBlocks]
  apply Finset.prod_congr rfl
  intro a ha
  rw [localComparison_eq_signedProduct]
  exact signedPrimePower_product (shiftBlockFamily h a) s q hq

#print axioms localComparison_as_paper_product
#print axioms localComparison_eq_signedProduct
#print axioms signedPrimePower_product
end PrimeShifts
