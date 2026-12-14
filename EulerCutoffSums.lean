module
public import EulerPaperFrequency
public import Mathlib.NumberTheory.Harmonic.Bounds
@[expose] public section

namespace PrimeShifts
open Finset

/-- A cutoff sum of log(n)/n is bounded using only the harmonic estimate;
no prime-distribution theorem is required. -/
theorem finite_log_over_n_bound (K : ℕ) (hK : 1 ≤ K) (P : Finset ℕ)
    (hp : ∀ p ∈ P, 1 ≤ p ∧ p ≤ K) :
    ∑ p ∈ P, Real.log p / p ≤ Real.log K * (1 + Real.log K) := by
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK)
  have hsub : P ⊆ Finset.Icc 1 K := by
    intro p hpP
    exact Finset.mem_Icc.mpr (hp p hpP)
  have hharm : (∑ p ∈ Finset.Icc 1 K, (p : ℝ)⁻¹) ≤ 1 + Real.log K := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log K
  have hsum : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ ∑ p ∈ Finset.Icc 1 K, (p : ℝ)⁻¹ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p _ _
    positivity
  calc
    _ ≤ ∑ p ∈ P, Real.log K * (p : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro p hpP
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (hp p hpP).1
      have hpK : (p : ℝ) ≤ K := by exact_mod_cast (hp p hpP).2
      have hl := Real.log_le_log hp0 hpK
      have hinv : 0 ≤ (p : ℝ)⁻¹ := by positivity
      simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hl hinv
    _ = Real.log K * ∑ p ∈ P, (p : ℝ)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ Real.log K * (1 + Real.log K) := mul_le_mul_of_nonneg_left (hsum.trans hharm) hlogK

/-- Any finite reciprocal-square tail above K is at most 1/K. -/
theorem finite_inverse_square_tail (K : ℕ) (hK : 0 < K) (P : Finset ℕ)
    (hp : ∀ p ∈ P, K < p) :
    ∑ p ∈ P, 1 / (p : ℝ)^2 ≤ 1 / (K : ℝ) := by
  let N := max K (P.sup id)
  have hKN : K ≤ N := le_max_left _ _
  have hsub : P ⊆ Finset.Ioc K N := by
    intro p hpP
    apply Finset.mem_Ioc.mpr
    refine ⟨hp p hpP, ?_⟩
    exact (Finset.le_sup (f := id) hpP).trans (le_max_right _ _)
  have hs : (∑ p ∈ P, ((p : ℝ)^2)⁻¹) ≤
      ∑ p ∈ Finset.Ioc K N, ((p : ℝ)^2)⁻¹ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p _ _
    positivity
  have ht := sum_Ioc_inv_sq_le_sub (α := ℝ) (Nat.ne_of_gt hK) hKN
  have hn : 0 ≤ (N : ℝ)⁻¹ := by positivity
  have hfinal : (∑ p ∈ P, ((p : ℝ)^2)⁻¹) ≤ (K : ℝ)⁻¹ :=
    hs.trans (ht.trans (sub_le_self _ hn))
  simpa only [one_div] using hfinal

#print axioms finite_log_over_n_bound
#print axioms finite_inverse_square_tail
end PrimeShifts
