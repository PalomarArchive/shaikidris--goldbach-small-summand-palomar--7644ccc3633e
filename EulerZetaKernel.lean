module
public import EulerZetaNormalize
@[expose] public section

namespace PrimeShifts
open Finset

/-- Exact factorization of a finite alternating zeta product into its pole
kernel and normalized zeta factors. The nonzero argument hypothesis is
necessary for cancelling the pole coordinate. -/
theorem alternating_zeta_factorization {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (z : ι → ℂ) (d : ι → ℕ)
    (hz : ∀ i ∈ S, z i ≠ 0) :
    (∏ i ∈ S, (riemannZeta (1 + z i)) ^ ((-1 : ℤ)^(d i))) =
      (∏ i ∈ S, (z i) ^ (-((-1 : ℤ)^(d i)))) *
      ∏ i ∈ S, if Even (d i) then z i * riemannZeta (1 + z i)
        else (z i * riemannZeta (1 + z i))⁻¹ := by
  classical
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases he : Even (d i)
  · have hsign : (-1 : ℤ)^(d i) = 1 := he.neg_one_pow
    simp [hsign, he, hz i hi]
  · have hsign : (-1 : ℤ)^(d i) = -1 := (Nat.not_even_iff_odd.mp he).neg_one_pow
    simp [hsign, he, hz i hi, mul_inv_rev, mul_comm]

/-- The comparison Euler product equals the paper's repeated-coordinate
pole kernel times a uniformly controlled normalized factor. -/
theorem paperComparison_normalized_kernel (m : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (h : Fin m → ℤ) (s : Fin m → ℂ) (δ : ℝ),
      0 ≤ δ → (∀ i, 0 < (s i).re) → (∀ i, ‖s i‖ ≤ δ) →
      (m : ℝ) * δ < r → C * ((m : ℝ) * δ) ≤ 1 / 2 →
      ∃ error : ℂ,
        (∏' p : Nat.Primes, paperComparisonFactor m h p.1 s) =
          (∏ U ∈ shiftSubsetFamily h,
            (∑ i ∈ U, s i) ^ (-((-1 : ℤ)^U.card))) * (1 + error) ∧
        ‖error‖ ≤ ((2 : ℝ)^m * (2 * C * ((m : ℝ) * δ))) *
          Real.exp ((2 : ℝ)^m * (2 * C * ((m : ℝ) * δ))) := by
  classical
  obtain ⟨r, C, hr, hC, hpole⟩ := zeta_normalized_pole_uniform
  refine ⟨r, C, hr, hC, ?_⟩
  intro h s δ hδ hs hnorm hrange hsmall
  let T := shiftSubsetFamily h
  let z := fun U : Finset (Fin m) => ∑ i ∈ U, s i
  have hT (U : Finset (Fin m)) (hU : U ∈ T) : U.Nonempty := by
    by_contra hn
    have he : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    subst U
    simp [T, shiftSubsetFamily] at hU
  have hz (U : Finset (Fin m)) (hU : U ∈ T) :
      z U ≠ 0 ∧ ‖z U‖ ≤ (m : ℝ) * δ := by
    have hsum : 0 < ∑ i ∈ U, (s i).re := Finset.sum_pos (fun i _ => hs i) (hT U hU)
    have hzero : z U ≠ 0 := by
      intro he
      have hre := congrArg Complex.re he
      simp only [z, Complex.re_sum, Complex.zero_re] at hre
      linarith
    have hcard : (U.card : ℝ) ≤ m := by
      have hh : U.card ≤ m := by simpa only [Fintype.card_fin] using U.card_le_univ
      exact_mod_cast hh
    refine ⟨hzero, ?_⟩
    dsimp [z]
    calc
      _ ≤ ∑ i ∈ U, ‖s i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ U, δ := Finset.sum_le_sum (fun i _ => hnorm i)
      _ = (U.card : ℝ) * δ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hδ
  have hb := normalized_zeta_family_bound T z (fun U => Even U.card) r C
    ((m : ℝ) * δ) hr hC (by positivity) hrange hsmall hpole hz
  have hcard : (T.card : ℝ) ≤ (2 : ℝ)^m := by
    have hh : T.card ≤ 2^m := by
      simpa only [Fintype.card_finset, Fintype.card_fin] using T.card_le_univ
    exact_mod_cast hh
  have ha : (T.card : ℝ) * (2 * C * ((m : ℝ) * δ)) ≤
      (2 : ℝ)^m * (2 * C * ((m : ℝ) * δ)) :=
    mul_le_mul_of_nonneg_right hcard (by positivity)
  have ha0 : 0 ≤ (T.card : ℝ) * (2 * C * ((m : ℝ) * δ)) := by positivity
  let error : ℂ := (∏ U ∈ T, if Even U.card then z U * riemannZeta (1 + z U)
    else (z U * riemannZeta (1 + z U))⁻¹) - 1
  refine ⟨error, ?_, ?_⟩
  · rw [(paperComparisonFactor_hasProd m h s hs).tprod_eq]
    change (∏ U ∈ T, (riemannZeta (1 + z U)) ^ ((-1 : ℤ)^U.card)) = _
    rw [alternating_zeta_factorization T z (fun U => U.card) (fun U hU => (hz U hU).1)]
    dsimp [error]
    ring
  · exact hb.trans (mul_le_mul ha (Real.exp_le_exp.mpr ha) (Real.exp_pos _).le (by positivity))

#print axioms paperComparison_normalized_kernel
#print axioms alternating_zeta_factorization
end PrimeShifts
