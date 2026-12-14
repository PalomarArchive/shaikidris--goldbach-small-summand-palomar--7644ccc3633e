module
public import EulerFamilyQuotient
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section

namespace PrimeShifts
open Finset

/-- Coordinate prime powers in the closed right half-plane have norm at most one. -/
theorem primePower_norm_le_one (q : ℝ) (s : ℂ) (hq : 1 ≤ q) (hs : 0 ≤ s.re) :
    ‖(q : ℂ) ^ (-s)‖ ≤ 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < q)]
  exact Real.rpow_le_one_of_one_le_of_nonpos hq (by simpa using neg_nonpos.mpr hs)

/-- A product of coordinate prime powers is the prime power of their sum. -/
theorem primePower_prod {ι : Type*} [DecidableEq ι] (U : Finset ι) (s : ι → ℂ)
    (q : ℝ) (hq : 0 < q) :
    (∏ i ∈ U, (q : ℂ) ^ (-s i)) = (q : ℂ) ^ (-(∑ i ∈ U, s i)) := by
  classical
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hq)
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, neg_add,
      Complex.cpow_add _ _ hq0, ih]

/-- The paper's prime-power monomials satisfy the local quotient bound uniformly
throughout the closed right half-plane. -/
theorem primePower_monomial_norm_le_one {ι : Type*} [DecidableEq ι]
    (U : Finset ι) (s : ι → ℂ) (q : ℝ) (hq : 1 ≤ q)
    (hs : ∀ i ∈ U, 0 ≤ (s i).re) :
    ‖∏ i ∈ U, (q : ℂ) ^ (-s i)‖ ≤ 1 := by
  rw [Complex.norm_prod]
  apply Finset.prod_le_one₀
  · intro i hi
    exact norm_nonneg _
  · intro i hi
    exact primePower_norm_le_one q (s i) hq (hs i hi)

/-- Uniform quotient estimate after substituting the complex prime powers used in
(A.4), valid for any family whose source and comparison subsets agree. -/
theorem primePower_family_quotient_error {ι : Type*} [DecidableEq ι]
    (T : Finset (Finset ι)) (s : ι → ℂ) (q : ℝ) (hq : 2 ≤ q)
    (hs : ∀ i, 0 ≤ (s i).re) :
    let z := fun i => (q : ℂ) ^ (-s i)
    let O := T.filter (fun U => ¬Even U.card)
    let E := T.filter (fun U => Even U.card)
    let Z := fun U : Finset ι => ∏ i ∈ U, z i
    let C := (O.card : ℝ)^2 * 2^O.card +
      (E.card : ℝ)^2 * 2^E.card +
      ((O.card : ℝ) + E.card) * ((E.card : ℝ) + (E.card : ℝ)^2 * 2^E.card)
    ‖primeSourceFamily T z q / localComparison O E Z q - 1‖ ≤
      ((2 * T.card + C * 2^E.card) * 2^(O.card + E.card)) / q^2 := by
  apply primeSourceFamily_quotient_error T (fun i => (q : ℂ) ^ (-s i)) q hq
  intro U hU
  exact primePower_monomial_norm_le_one U s q (by linarith) (fun i _ => hs i)

#print axioms primePower_family_quotient_error
#print axioms primePower_norm_le_one
#print axioms primePower_prod
#print axioms primePower_monomial_norm_le_one
end PrimeShifts
