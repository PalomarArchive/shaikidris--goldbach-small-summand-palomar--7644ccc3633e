module
public import EulerZetaKernel
@[expose] public section

namespace PrimeShifts
open Finset

/-- The alternating pole exponents in a nonempty coordinate block sum to one. -/
theorem nonempty_block_pole_exponent {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (hS : S.Nonempty) :
    (∑ U ∈ S.powerset.erase ∅, -((-1 : ℤ)^U.card)) = 1 := by
  have h := nonemptySubsetSigns_product S (fun _ => (1 : ℂ))
  have hz : (∏ i ∈ S, (1 - (1 : ℂ))) = 0 := by
    obtain ⟨i, hi⟩ := hS
    exact Finset.prod_eq_zero hi (by simp)
  rw [hz] at h
  simp only [Finset.prod_const_one, mul_one, zero_sub] at h
  have hi : (∑ U ∈ S.powerset.erase ∅, (-1 : ℤ)^U.card) = -1 := by
    exact_mod_cast h
  rw [Finset.sum_neg_distrib, hi]
  norm_num

/-- The total pole exponent is the number of distinct shift blocks. -/
theorem shiftFamily_pole_exponent (m : ℕ) (h : Fin m → ℤ) :
    (∑ U ∈ shiftSubsetFamily h, -((-1 : ℤ)^U.card)) = (shiftValues h).card := by
  classical
  rw [shiftSubsetFamily_eq_biUnion, Finset.sum_biUnion]
  · calc
      _ = ∑ _a ∈ shiftValues h, (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro a ha
        obtain ⟨i, _, hia⟩ := Finset.mem_image.mp ha
        have hb : (coordinateShiftBlock h a).Nonempty := by
          refine ⟨i, ?_⟩
          simp only [coordinateShiftBlock, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hia
        exact nonempty_block_pole_exponent (coordinateShiftBlock h a) hb
      _ = _ := by simp
  · intro a ha b hb hab
    exact shiftBlockFamily_disjoint h hab

/-- Products of integer powers combine when the base is nonzero. -/
theorem product_zpow_eq_zpow_sum {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (a : ℂ) (ha : a ≠ 0) (e : ι → ℤ) :
    (∏ i ∈ S, a^(e i)) = a^(∑ i ∈ S, e i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add₀ ha, ih]

/-- Scaling all coordinates by L produces precisely one inverse factor
of L per distinct shift block in the repeated-coordinate pole kernel. -/
theorem paper_pole_kernel_scale (m : ℕ) (h : Fin m → ℤ) (u : Fin m → ℂ)
    (L : ℂ) (hL : L ≠ 0) :
    (∏ U ∈ shiftSubsetFamily h,
      (∑ i ∈ U, u i / L) ^ (-((-1 : ℤ)^U.card))) =
      (∏ U ∈ shiftSubsetFamily h,
        (∑ i ∈ U, u i) ^ (-((-1 : ℤ)^U.card))) *
        L^(-((shiftValues h).card : ℤ)) := by
  classical
  let T := shiftSubsetFamily h
  let e := fun U : Finset (Fin m) => -((-1 : ℤ)^U.card)
  change (∏ U ∈ T, (∑ i ∈ U, u i / L) ^ e U) =
    (∏ U ∈ T, (∑ i ∈ U, u i) ^ e U) * L^(-((shiftValues h).card : ℤ))
  calc
    _ = ∏ U ∈ T, ((∑ i ∈ U, u i)^e U * L^(-e U)) := by
      apply Finset.prod_congr rfl
      intro U hU
      rw [← Finset.sum_div, div_zpow, div_eq_mul_inv]
      simp only [zpow_neg]
    _ = (∏ U ∈ T, (∑ i ∈ U, u i)^e U) * ∏ U ∈ T, L^(-e U) := by
      rw [Finset.prod_mul_distrib]
    _ = _ := by
      rw [product_zpow_eq_zpow_sum T L hL, Finset.sum_neg_distrib]
      have hh : (∑ U ∈ T, e U) = ((shiftValues h).card : ℤ) := shiftFamily_pole_exponent m h
      rw [hh]

/-- The paper's comparison Euler product in scaled coordinates is its
L^(-t) kernel times a uniformly controlled relative error. -/
theorem paperComparison_scaled_kernel (m : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (h : Fin m → ℤ) (u : Fin m → ℂ) (L ρ : ℝ),
      0 < L → 0 ≤ ρ → (∀ i, 0 < (u i).re) → (∀ i, ‖u i‖ ≤ ρ) →
      (m : ℝ) * (ρ / L) < r → C * ((m : ℝ) * (ρ / L)) ≤ 1 / 2 →
      ∃ error : ℂ,
        (∏' p : Nat.Primes, paperComparisonFactor m h p.1 (fun i => u i / (L : ℂ))) =
          ((L : ℂ)^(-((shiftValues h).card : ℤ)) *
            ∏ U ∈ shiftSubsetFamily h,
              (∑ i ∈ U, u i) ^ (-((-1 : ℤ)^U.card))) * (1 + error) ∧
        ‖error‖ ≤ ((2 : ℝ)^m * (2 * C * ((m : ℝ) * (ρ / L)))) *
          Real.exp ((2 : ℝ)^m * (2 * C * ((m : ℝ) * (ρ / L)))) := by
  obtain ⟨r, C, hr, hC, hh⟩ := paperComparison_normalized_kernel m
  refine ⟨r, C, hr, hC, ?_⟩
  intro h u L ρ hL hρ hu hnorm hrange hsmall
  have hLne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hL)
  have hs (i : Fin m) : 0 < (u i / (L : ℂ)).re := by
    rw [Complex.div_ofReal_re]
    exact div_pos (hu i) hL
  have hnorm' (i : Fin m) : ‖u i / (L : ℂ)‖ ≤ ρ / L := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    exact div_le_div_of_nonneg_right (hnorm i) hL.le
  obtain ⟨error, heq, herr⟩ := hh h (fun i => u i / (L : ℂ)) (ρ / L)
    (div_nonneg hρ hL.le) hs hnorm' hrange hsmall
  refine ⟨error, ?_, herr⟩
  rw [paper_pole_kernel_scale m h u (L : ℂ) hLne] at heq
  simpa only [mul_comm] using heq

#print axioms paperComparison_scaled_kernel
#print axioms product_zpow_eq_zpow_sum
#print axioms paper_pole_kernel_scale
#print axioms nonempty_block_pole_exponent
#print axioms shiftFamily_pole_exponent
end PrimeShifts
