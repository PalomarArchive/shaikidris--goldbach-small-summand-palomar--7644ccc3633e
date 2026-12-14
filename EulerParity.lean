module
public import EulerLocalFactors
public import EulerFirstOrder
@[expose] public section

namespace PrimeShifts
open Finset

/-- Separate the nonempty subsets into the two exponent parities of the
comparison Euler factor. This holds for repeated-coordinate groups. -/
theorem nonemptySubsetSigns_parity {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (z : ι → ℂ) :
    (∑ U ∈ S.powerset.erase ∅, (-1 : ℂ) ^ U.card * ∏ i ∈ U, z i) =
      (∑ U ∈ (S.powerset.erase ∅).filter (fun U => Even U.card), ∏ i ∈ U, z i) -
      (∑ U ∈ (S.powerset.erase ∅).filter (fun U => ¬ Even U.card), ∏ i ∈ U, z i) := by
  classical
  let T := S.powerset.erase ∅
  have hsplit := sum_filter_add_sum_filter_not T (fun U => Even U.card)
    (fun U => (-1 : ℂ) ^ U.card * ∏ i ∈ U, z i)
  have heven :
      (∑ U ∈ T.filter (fun U => Even U.card), (-1 : ℂ) ^ U.card * ∏ i ∈ U, z i) =
        ∑ U ∈ T.filter (fun U => Even U.card), ∏ i ∈ U, z i := by
    apply sum_congr rfl
    intro U hU
    rw [(mem_filter.mp hU).2.neg_one_pow, one_mul]
  have hodd :
      (∑ U ∈ T.filter (fun U => ¬Even U.card), (-1 : ℂ) ^ U.card * ∏ i ∈ U, z i) =
        -(∑ U ∈ T.filter (fun U => ¬Even U.card), ∏ i ∈ U, z i) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro U hU
    rw [(Nat.not_even_iff_odd.mp (mem_filter.mp hU).2).neg_one_pow, neg_one_mul]
  rw [← hsplit, heven, hodd, sub_eq_add_neg]

#print axioms nonemptySubsetSigns_parity
end PrimeShifts

namespace PrimeShifts

/-- First-order expansion for a quotient of finite products. This keeps
the numerator zero case and bounds only the denominator away from zero. -/
theorem quotient_linear_remainder
    (N D u v rN rD : ℂ) (a b c d : ℝ)
    (hN : N = 1 + u + rN) (hD : D = 1 + v + rD)
    (hRN : ‖rN‖ ≤ a) (hRD : ‖rD‖ ≤ b)
    (hUV : ‖u - v‖ ≤ c) (hDclose : ‖D - 1‖ ≤ d)
    (hDnz : D ≠ 0) :
    ‖N / D - 1 - (u - v)‖ ≤
      (a + b + c * d) / ‖D‖ := by
  have hid : N / D - 1 - (u - v) =
      (rN - rD - (u - v) * (D - 1)) / D := by
    have hd : 1 + v + rD ≠ 0 := by simpa only [hD] using hDnz
    rw [hN, hD]
    field_simp
    ring
  rw [hid, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ ‖rN - rD‖ + ‖(u - v) * (D - 1)‖ := norm_sub_le _ _
    _ ≤ (‖rN‖ + ‖rD‖) + (‖u - v‖ * ‖D - 1‖) := by
      rw [norm_mul]
      exact add_le_add (norm_sub_le _ _) (le_refl _)
    _ ≤ _ := add_le_add (add_le_add hRN hRD)
      (mul_le_mul hUV hDclose (norm_nonneg _) ((norm_nonneg _).trans hUV))

#print axioms quotient_linear_remainder
end PrimeShifts

namespace PrimeShifts

open Finset

/-- Good primes preserve exactly the nonempty coordinate subsets of each
equal-shift group, even when several coordinates carry the same shift. -/
theorem goodPrime_allowed_iff_sameShift {ι : Type*} [DecidableEq ι]
    (h : ι → ℤ) (p : ℕ) (B : Finset ι)
    (hnonzero : ∀ i, h i % (p : ℤ) ≠ 0)
    (hseparate : ∀ i j, h i % (p : ℤ) = h j % (p : ℤ) ↔ h i = h j) :
    (∃ i ∈ B, h i % (p : ℤ) ≠ 0 ∧
      ∀ j ∈ B, h j % (p : ℤ) = h i % (p : ℤ)) ↔
    (∃ i ∈ B, ∀ j ∈ B, h j = h i) := by
  constructor
  · rintro ⟨i, hi, _, h⟩
    exact ⟨i, hi, fun j hj => (hseparate j i).mp (h j hj)⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, hnonzero i, fun j hj => (hseparate j i).mpr (h j hj)⟩

#print axioms goodPrime_allowed_iff_sameShift
end PrimeShifts

namespace PrimeShifts
open Finset

/-- Comparison factor from its odd numerator and even denominator
coordinate subsets. -/
noncomputable def localComparison {ι : Type*} (O E : Finset ι)
    (z : ι → ℂ) (q : ℝ) : ℂ :=
  (∏ i ∈ O, (1 - z i / (q : ℂ))) /
    (∏ i ∈ E, (1 - z i / (q : ℂ)))

/-- Its first-order term is the signed subset sum. The only denominator
assumption is nonvanishing; the displayed bound exposes its exact norm. -/
theorem localComparison_firstOrder
    {ι : Type*} [DecidableEq ι] (O E : Finset ι) (z : ι → ℂ) (q : ℝ)
    (hq : 1 ≤ q) (hzO : ∀ i ∈ O, ‖z i‖ ≤ 1) (hzE : ∀ i ∈ E, ‖z i‖ ≤ 1)
    (hD : (∏ i ∈ E, (1 - z i / (q : ℂ))) ≠ 0) :
    ‖localComparison O E z q - 1 -
      ((∑ i ∈ E, z i / (q : ℂ)) - ∑ i ∈ O, z i / (q : ℂ))‖ ≤
      (((O.card : ℝ)^2 * 2^O.card +
          (E.card : ℝ)^2 * 2^E.card +
          ((O.card : ℝ) + E.card) *
            ((E.card : ℝ) + (E.card : ℝ)^2 * 2^E.card)) / q^2) /
        ‖∏ i ∈ E, (1 - z i / (q : ℂ))‖ := by
  classical
  let N : ℂ := ∏ i ∈ O, (1 - z i / (q : ℂ))
  let D : ℂ := ∏ i ∈ E, (1 - z i / (q : ℂ))
  let u : ℂ := -(∑ i ∈ O, z i / (q : ℂ))
  let v : ℂ := -(∑ i ∈ E, z i / (q : ℂ))
  let rN : ℂ := N - 1 - u
  let rD : ℂ := D - 1 - v
  let cO : ℝ := (O.card : ℝ)^2 * 2^O.card
  let cE : ℝ := (E.card : ℝ)^2 * 2^E.card
  have hqpos : 0 < q := by linarith
  have hqc : (0 : ℝ) ≤ q^2 := sq_nonneg _
  have hNerr : ‖rN‖ ≤ cO / q^2 := by
    have h := norm_prod_one_add_sub_linear_uniform O (fun i => -z i) q hq
      (fun i hi => by simpa using hzO i hi)
    simpa [rN, N, u, cO, neg_div, sum_neg_distrib, sub_eq_add_neg] using h
  have hDerr : ‖rD‖ ≤ cE / q^2 := by
    have h := norm_prod_one_add_sub_linear_uniform E (fun i => -z i) q hq
      (fun i hi => by simpa using hzE i hi)
    simpa [rD, D, v, cE, neg_div, sum_neg_distrib, sub_eq_add_neg] using h
  have hsum (S : Finset ι) (hz : ∀ i ∈ S, ‖z i‖ ≤ 1) :
      ‖∑ i ∈ S, z i / (q : ℂ)‖ ≤ (S.card : ℝ) / q := by
    calc
      _ ≤ ∑ i ∈ S, ‖z i / (q : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ S, 1 / q := by
        apply sum_le_sum
        intro i hi
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hqpos]
        exact div_le_div_of_nonneg_right (hz i hi) hqpos.le
      _ = _ := by simp; ring
  have hu : ‖u‖ ≤ (O.card : ℝ) / q := by simpa [u] using hsum O hzO
  have hv : ‖v‖ ≤ (E.card : ℝ) / q := by simpa [v] using hsum E hzE
  have huv : ‖u - v‖ ≤ ((O.card : ℝ) + E.card) / q := by
    have h := (norm_sub_le u v).trans (add_le_add hu hv)
    rwa [← add_div] at h
  have hdclose : ‖D - 1‖ ≤ ((E.card : ℝ) + cE) / q := by
    have h := (norm_add_le v rD).trans (add_le_add hv hDerr)
    have hid : v + rD = D - 1 := by dsimp [rD]; ring
    rw [hid] at h
    have hcE : 0 ≤ cE := by dsimp [cE]; positivity
    have hq2 : cE / q^2 ≤ cE / q := by
      apply div_le_div_of_nonneg_left hcE hqpos
      nlinarith
    have hbound : ‖D - 1‖ ≤ (E.card : ℝ) / q + cE / q :=
      h.trans (add_le_add (le_refl _) hq2)
    rwa [← add_div] at hbound
  have hNident : N = 1 + u + rN := by dsimp [rN]; ring
  have hDident : D = 1 + v + rD := by dsimp [rD]; ring
  have h := quotient_linear_remainder N D u v rN rD (cO / q^2) (cE / q^2)
    (((O.card : ℝ) + E.card) / q) (((E.card : ℝ) + cE) / q)
    hNident hDident hNerr hDerr huv hdclose hD
  have heq : N / D - 1 - (u - v) =
      localComparison O E z q - 1 -
        ((∑ i ∈ E, z i / (q : ℂ)) - ∑ i ∈ O, z i / (q : ℂ)) := by
    dsimp [localComparison, N, D, u, v]
    ring
  rw [heq] at h
  have halg : cO / q^2 + cE / q^2 +
      (((O.card : ℝ) + E.card) / q) * (((E.card : ℝ) + cE) / q) =
      (cO + cE + ((O.card : ℝ) + E.card) * ((E.card : ℝ) + cE)) / q^2 := by
    field_simp
  rw [halg] at h
  exact h

#print axioms localComparison_firstOrder
end PrimeShifts
