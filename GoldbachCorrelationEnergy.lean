module
public import Goldbach.Definitions
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

open Finset
open scoped BigOperators Topology
open Filter Asymptotics

namespace Goldbach

/-- Weighted Cauchy--Schwarz, the pointwise step in the finite Young bound
for the cross-correlation energy of two finite sequences. -/
theorem weighted_crossCorrelation_sq_le (s : Finset ℤ) (f g : ℤ → ℝ) (d : ℤ) :
    (∑ j ∈ s, f j * g (j + d)) ^ 2 ≤
      (∑ j ∈ s, |f j|) * ∑ j ∈ s, |f j| * (g (j + d)) ^ 2 := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun j _ => abs_nonneg (f j))
    (fun j _ => mul_nonneg (abs_nonneg (f j)) (sq_nonneg _))
  intro j hj
  have h : |f j| ^ 2 = (f j) ^ 2 := sq_abs (f j)
  calc
    (f j * g (j+d)) ^ 2 = (f j) ^ 2 * (g (j+d)) ^ 2 := by ring
    _ ≤ |f j| * (|f j| * (g (j+d)) ^ 2) := by
      rw [← h]
      ring_nf
      exact le_rfl

/-- Summed finite Young bound, provided each shifted square mass is at most B. -/
theorem crossCorrelation_energy_le (s t : Finset ℤ) (f g : ℤ → ℝ) (B : ℝ)
    (hB : ∀ j ∈ s, ∑ d ∈ t, (g (j+d)) ^ 2 ≤ B) :
    (∑ d ∈ t, (∑ j ∈ s, f j * g (j+d)) ^ 2) ≤
       (∑ j ∈ s, |f j|) ^ 2 * B := by
  let A := ∑ j ∈ s, |f j|
  have hA : 0 ≤ A := Finset.sum_nonneg (fun j hj => abs_nonneg _)
  calc
    _ ≤ ∑ d ∈ t, A * ∑ j ∈ s, |f j| * (g (j+d)) ^ 2 := by
      apply Finset.sum_le_sum
      intro d hd
      exact weighted_crossCorrelation_sq_le s f g d
    _ = A * ∑ j ∈ s, |f j| * ∑ d ∈ t, (g (j+d)) ^ 2 := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum]
    _ ≤ A * ∑ j ∈ s, |f j| * B := by
      apply mul_le_mul_of_nonneg_left _ hA
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (hB j hj) (abs_nonneg _)
    _ = (∑ j ∈ s, |f j|) ^ 2 * B := by
      rw [← Finset.sum_mul]
      dsimp [A]
      ring

/-- Finite Young inequality when the second sequence is supported on `s`. -/
theorem finite_crossCorrelation_energy (s t : Finset ℤ) (f g : ℤ → ℝ)
    (hsupport : ∀ j, j ∉ s → g j = 0) :
    (∑ d ∈ t, (∑ j ∈ s, f j * g (j+d)) ^ 2) ≤
      (∑ j ∈ s, |f j|) ^ 2 * (∑ j ∈ s, (g j) ^ 2) := by
  apply crossCorrelation_energy_le
  intro j hj
  let u := s ∪ t.image (fun d => j+d)
  have hsum : (∑ x ∈ s, (g x) ^ 2) = ∑ x ∈ u, (g x) ^ 2 := by
    apply Finset.sum_subset (Finset.subset_union_left)
    intro x hx hnot
    simp [hsupport x hnot]
  rw [hsum]
  apply Finset.sum_le_sum_of_injOn (fun d => j+d)
  · intro a ha b hb hab
    exact add_left_cancel hab
  · intro x hx
    exact Finset.mem_union_right _ hx
  · intro a ha
    exact le_rfl
  · intro a ha hnot
    exact sq_nonneg _

theorem weighted_correlation_sq_le (s : Finset ℤ) (r : ℤ → ℝ) (d : ℤ) :
    (∑ j ∈ s, r j * r (j + d)) ^ 2 ≤
      (∑ j ∈ s, |r j|) * ∑ j ∈ s, |r j| * (r (j + d)) ^ 2 :=
  weighted_crossCorrelation_sq_le s r r d

theorem correlation_energy_le (s t : Finset ℤ) (r : ℤ → ℝ) (B : ℝ)
    (hB : ∀ j ∈ s, ∑ d ∈ t, (r (j+d)) ^ 2 ≤ B) :
    (∑ d ∈ t, (∑ j ∈ s, r j * r (j+d)) ^ 2) ≤
       (∑ j ∈ s, |r j|) ^ 2 * B :=
  crossCorrelation_energy_le s t r r B hB

theorem finite_autocorrelation_energy (s t : Finset ℤ) (r : ℤ → ℝ)
    (hsupport : ∀ j, j ∉ s → r j = 0) :
    (∑ d ∈ t, (∑ j ∈ s, r j * r (j+d)) ^ 2) ≤
      (∑ j ∈ s, |r j|) ^ 2 * (∑ j ∈ s, (r j) ^ 2) :=
  finite_crossCorrelation_energy s t r r hsupport

/-- The inequality in Appendix B in the manuscript's autocorrelation notation. -/
theorem autocorr_energy_le (h : ℕ) (r : ℤ → ℝ)
    (hsupport : ∀ j, j ∉ Finset.Icc (1 : ℤ) (h : ℤ) → r j = 0) :
    (∑ d ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), (autocorr r h d)^2) ≤
      (∑ j ∈ Finset.Icc (1 : ℤ) (h : ℤ), |r j|)^2 *
        (∑ j ∈ Finset.Icc (1 : ℤ) (h : ℤ), (r j)^2) := by
  exact finite_autocorrelation_energy _ _ r hsupport

/-- The bounded-interval von Mangoldt discrepancy used as the analytic input. -/
noncomputable def mangoldtModelError (h w : ℕ) (j : ℤ) : ℝ :=
  if 1 ≤ j ∧ j ≤ (h : ℤ) then
    ArithmeticFunction.vonMangoldt j.toNat -
      (if Nat.Coprime j.toNat (primorial w) then
        (primorial w : ℝ) / (Nat.totient (primorial w) : ℝ) else 0)
  else 0

/-- Error incurred when replacing von Mangoldt by the paper's prime weight. -/
noncomputable def primeWeightReplacementError (h : ℕ) (j : ℤ) : ℝ :=
  if 1 ≤ j ∧ j ≤ (h : ℤ) then
    (if j.toNat ∈ oddPrimesUpTo h then Real.log (h : ℝ) else 0) -
      ArithmeticFunction.vonMangoldt j.toNat
  else 0

theorem primeWeightReplacementError_supported (h : ℕ) (j : ℤ)
    (hj : j ∉ Finset.Icc (1 : ℤ) (h : ℤ)) : primeWeightReplacementError h j = 0 := by
  simp only [Finset.mem_Icc, not_and] at hj
  have hnot : ¬ (1 ≤ j ∧ j ≤ (h : ℤ)) := by tauto
  simp [primeWeightReplacementError, hnot]

theorem smallSummandError_eq_mangoldt_add_replacement (h w : ℕ) (j : ℤ) :
    smallSummandError h w j = mangoldtModelError h w j + primeWeightReplacementError h j := by
  by_cases hj : 1 ≤ j ∧ j ≤ (h : ℤ)
  · simp [smallSummandError, mangoldtModelError, primeWeightReplacementError, hj]
  · simp [smallSummandError, mangoldtModelError, primeWeightReplacementError, hj]

/-- Appendix B's convolution estimate for the actual prime-weight replacement. -/
theorem primeWeightReplacementEnergy_le (h : ℕ) :
    (∑ d ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
       (autocorr (primeWeightReplacementError h) h d)^2) ≤
    (∑ j ∈ Finset.Icc (1 : ℤ) (h : ℤ), |primeWeightReplacementError h j|)^2 *
    (∑ j ∈ Finset.Icc (1 : ℤ) (h : ℤ), (primeWeightReplacementError h j)^2) := by
  exact autocorr_energy_le h _ (primeWeightReplacementError_supported h)

/-- Exact replacement error at odd primes in the summand range. -/
theorem primeWeightReplacement_on_odd_prime {h p : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hph : p ≤ h) :
    primeWeightReplacementError h (p : ℤ) = Real.log (h : ℝ) - Real.log (p : ℝ) := by
  have hi : 1 ≤ (p : ℤ) ∧ (p : ℤ) ≤ (h : ℤ) := by
    constructor
    · exact_mod_cast (show 1 ≤ p by omega)
    · exact_mod_cast hph
  have hmem : p ∈ oddPrimesUpTo h := by simp [oddPrimesUpTo, hp3, hph, hp]
  simp [primeWeightReplacementError, hi, hmem, ArithmeticFunction.vonMangoldt_apply_prime hp]

/-- Non-prime-powers have zero replacement error. -/
theorem primeWeightReplacement_on_non_prime_power (h n : ℕ) (hn : ¬ IsPrimePow n) :
    primeWeightReplacementError h (n : ℤ) = 0 := by
  have hnp : ¬ n.Prime := fun hp => hn hp.isPrimePow
  have hz : ArithmeticFunction.vonMangoldt n = 0 := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn
  simp [primeWeightReplacementError, oddPrimesUpTo, hnp, hz]

/-- The excluded even prime contributes a single `-log 2` term. -/
theorem primeWeightReplacement_on_two {h : ℕ} (hh : 2 ≤ h) :
    primeWeightReplacementError h 2 = -Real.log 2 := by
  have hi : (1 : ℤ) ≤ 2 ∧ (2 : ℤ) ≤ h := by
    constructor
    · norm_num
    · exact_mod_cast hh
  simp [primeWeightReplacementError, hi, oddPrimesUpTo,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]

/-- Prime-weight replacement has cube-scale energy when its two masses have
    a common quantitative bound. -/
theorem primeWeightReplacementEnergy_le_cube (h : ℕ) (Q : ℝ)
    (h1 : (∑ j ∈ Finset.Icc (1 : ℤ) (h : ℤ), |primeWeightReplacementError h j|) ≤ Q)
    (h2 : (∑ j ∈ Finset.Icc (1 : ℤ) (h : ℤ), (primeWeightReplacementError h j)^2) ≤ Q) :
    (∑ d ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), (autocorr (primeWeightReplacementError h) h d)^2) ≤ Q^3 := by
  have hA : 0 ≤ ∑ j ∈ Finset.Icc (1 : ℤ) (h : ℤ), |primeWeightReplacementError h j| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hB : 0 ≤ ∑ j ∈ Finset.Icc (1 : ℤ) (h : ℤ), (primeWeightReplacementError h j)^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc
    _ ≤ (∑ j ∈ Finset.Icc (1 : ℤ) (h : ℤ), |primeWeightReplacementError h j|)^2 *
        (∑ j ∈ Finset.Icc (1 : ℤ) (h : ℤ), (primeWeightReplacementError h j)^2) := primeWeightReplacementEnergy_le h
    _ ≤ Q^2 * Q := by gcongr
    _ = Q^3 := by ring

/-- The total logarithmic deficit on primes is `O(x / log x)`. -/
theorem prime_log_defect_isBigO :
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x - Chebyshev.theta x)
      =O[atTop] (fun x : ℝ => x / Real.log x) := by
  have hb := Chebyshev.primeCounting_sub_theta_div_log_isBigO.mul
    (Asymptotics.isBigO_refl (fun x : ℝ => Real.log x) atTop)
  apply hb.congr'
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hl : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    field_simp
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hl : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    field_simp

/-- The total von Mangoldt weight on non-primes (proper prime powers) is `O(√x)`. -/
theorem nonprime_mangoldt_sum_isBigO :
    (fun x : ℝ => ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ n.Prime),
      ArithmeticFunction.vonMangoldt n) =O[atTop] (fun x : ℝ => Real.sqrt x) := by
  apply Chebyshev.isBigO_psi_sub_theta_sqrt.congr'
  · filter_upwards [] with x
    exact Chebyshev.psi_sub_theta_eq_sum_not_prime x
  · rfl

#print axioms nonprime_mangoldt_sum_isBigO
#print axioms prime_log_defect_isBigO
#print axioms primeWeightReplacement_on_two
#print axioms primeWeightReplacement_on_non_prime_power
#print axioms primeWeightReplacement_on_odd_prime
#print axioms primeWeightReplacementEnergy_le_cube
#print axioms primeWeightReplacementEnergy_le
#print axioms smallSummandError_eq_mangoldt_add_replacement
#print axioms finite_autocorrelation_energy
#print axioms autocorr_energy_le
#print axioms weighted_correlation_sq_le
#print axioms correlation_energy_le
end Goldbach
