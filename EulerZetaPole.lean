module
public import EulerGlobalFrequency
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
@[expose] public section

namespace PrimeShifts
open Filter Complex
open scoped Topology

/-- Uniform local linear error for the normalized zeta factor at its pole.
The radius and constant do not depend on the direction of approach. -/
theorem zeta_normalized_pole_uniform :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ < r →
      ‖z * riemannZeta (1 + z) - 1‖ ≤ C * ‖z‖ := by
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp
    (isBigO_riemannZeta_sub_one_div (F := ℂ))
  simp only [norm_one, mul_one] at hc
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hc
  refine ⟨r, max c 0, hr, le_max_right _ _, ?_⟩
  intro z hz hzr
  have hnear : ‖riemannZeta (1 + z) - 1 / ((1 + z) - 1)‖ ≤ c := by
    apply hball
    simp only [dist_eq_norm]
    simpa using hzr
  have hid : z * riemannZeta (1 + z) - 1 =
      z * (riemannZeta (1 + z) - 1 / ((1 + z) - 1)) := by
    simp only [add_sub_cancel_left]
    field_simp [hz]
  rw [hid, norm_mul]
  have hn := mul_le_mul_of_nonneg_left (hnear.trans (le_max_left c 0)) (norm_nonneg z)
  nlinarith

/-- Each comparison Euler factor has the reciprocal zeta value as its
infinite product in the half-plane of absolute convergence. -/
theorem zeta_comparison_factor_hasProd (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => 1 - (p : ℂ)^(-s)) (riemannZeta s)⁻¹ := by
  have h := (riemannZeta_eulerProduct_hasProd hs).inv₀ (riemannZeta_ne_zero_of_one_lt_re hs)
  simpa only [inv_inv] using h

/-- The inverse comparison factors recover the zeta value. -/
theorem zeta_inverse_comparison_factor_hasProd (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => (1 - (p : ℂ)^(-s))⁻¹) (riemannZeta s) :=
  riemannZeta_eulerProduct_hasProd hs

/-- A finite family of direct or reciprocal comparison factors has the
corresponding product of zeta values. -/
theorem zeta_comparison_family_hasProd {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (s : ι → ℂ) (P : ι → Prop) [DecidablePred P]
    (hs : ∀ i ∈ S, 1 < (s i).re) :
    HasProd (fun p : Nat.Primes => ∏ i ∈ S,
      if P i then (1 - (p : ℂ)^(-s i)) else (1 - (p : ℂ)^(-s i))⁻¹)
      (∏ i ∈ S, if P i then (riemannZeta (s i))⁻¹ else riemannZeta (s i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hi' : 1 < (s i).re := hs i (Finset.mem_insert_self i S)
    have hS : ∀ j ∈ S, 1 < (s j).re := fun j hj => hs j (Finset.mem_insert_of_mem hj)
    have hterm : HasProd (fun p : Nat.Primes =>
        if P i then (1 - (p : ℂ)^(-s i)) else (1 - (p : ℂ)^(-s i))⁻¹)
        (if P i then (riemannZeta (s i))⁻¹ else riemannZeta (s i)) := by
      by_cases hp : P i
      · simpa [hp] using zeta_comparison_factor_hasProd (s i) hi'
      · simpa [hp] using zeta_inverse_comparison_factor_hasProd (s i) hi'
    simpa only [Finset.prod_insert hi] using hterm.mul (ih hS)

/-- The comparison Euler product is exactly the finite product of zeta
values with the alternating exponents in the manuscript. -/
theorem paperComparisonFactor_hasProd (m : ℕ) (h : Fin m → ℤ) (s : Fin m → ℂ)
    (hs : ∀ i, 0 < (s i).re) :
    HasProd (fun p : Nat.Primes => paperComparisonFactor m h p.1 s)
      (∏ U ∈ shiftSubsetFamily h,
        (riemannZeta (1 + ∑ i ∈ U, s i)) ^ ((-1 : ℤ)^U.card)) := by
  classical
  let T := shiftSubsetFamily h
  have hpos (U : Finset (Fin m)) (hU : U ∈ T) :
      1 < (1 + ∑ i ∈ U, s i).re := by
    have hne : U.Nonempty := by
      by_contra hn
      have he : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      subst U
      simp [T, shiftSubsetFamily] at hU
    have hsum : 0 < ∑ i ∈ U, (s i).re :=
      Finset.sum_pos (fun i _ => hs i) hne
    simp only [Complex.add_re, Complex.one_re, Complex.re_sum]
    linarith
  have hfamily := zeta_comparison_family_hasProd T (fun U => 1 + ∑ i ∈ U, s i)
    (fun U => ¬Even U.card) hpos
  have hpoint (p : Nat.Primes) : paperComparisonFactor m h p.1 s =
      ∏ U ∈ T, if ¬Even U.card then (1 - (p : ℂ)^(-(1 + ∑ i ∈ U, s i)))
        else (1 - (p : ℂ)^(-(1 + ∑ i ∈ U, s i)))⁻¹ := by
    have hp0 : 0 < (p.1 : ℝ) := by exact_mod_cast p.2.pos
    unfold paperComparisonFactor
    rw [← localComparison_as_paper_product h s p.1 hp0, localComparison_eq_signedProduct,
      signedPrimePower_product T s p.1 hp0]
    apply Finset.prod_congr rfl
    intro U hU
    by_cases he : Even U.card
    · have hsign : (-1 : ℤ)^U.card = 1 := he.neg_one_pow
      simp [pow_succ, hsign, he]
    · have hsign : (-1 : ℤ)^U.card = -1 := (Nat.not_even_iff_odd.mp he).neg_one_pow
      simp [pow_succ, hsign, he]
  have htarget : (∏ U ∈ T, if ¬Even U.card then (riemannZeta (1 + ∑ i ∈ U, s i))⁻¹
      else riemannZeta (1 + ∑ i ∈ U, s i)) =
      ∏ U ∈ T, (riemannZeta (1 + ∑ i ∈ U, s i)) ^ ((-1 : ℤ)^U.card) := by
    apply Finset.prod_congr rfl
    intro U hU
    by_cases he : Even U.card
    · have hsign : (-1 : ℤ)^U.card = 1 := he.neg_one_pow
      simp [hsign, he]
    · have hsign : (-1 : ℤ)^U.card = -1 := (Nat.not_even_iff_odd.mp he).neg_one_pow
      simp [hsign, he]
  rw [htarget] at hfamily
  convert hfamily using 1
  funext p
  exact hpoint p

#print axioms paperComparisonFactor_hasProd
#print axioms zeta_comparison_family_hasProd
#print axioms zeta_comparison_factor_hasProd
#print axioms zeta_inverse_comparison_factor_hasProd
#print axioms zeta_normalized_pole_uniform
end PrimeShifts
