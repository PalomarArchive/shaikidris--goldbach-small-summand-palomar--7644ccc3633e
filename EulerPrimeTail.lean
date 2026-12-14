module
public import EulerGoodProducts
public import Mathlib.Data.Nat.Factorization.Basic
@[expose] public section

namespace PrimeShifts
open Finset

/-- The sum of logarithms of any distinct prime divisors is bounded by the
logarithm of the positive integer they divide. -/
theorem sum_log_prime_divisors_le (N : ℕ) (hN : 0 < N) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ p ∣ N) :
    ∑ p ∈ P, Real.log (p : ℝ) ≤ Real.log N := by
  have hsubset : P ⊆ N.primeFactors := by
    intro p hpP
    exact Nat.mem_primeFactors.mpr ⟨(hp p hpP).1, (hp p hpP).2, ne_of_gt hN⟩
  have hdiv : (∏ p ∈ P, p) ∣ N :=
    (Finset.prod_dvd_prod_of_subset P N.primeFactors id hsubset).trans
      (Nat.prod_primeFactors_dvd N)
  have hle : (∏ p ∈ P, p) ≤ N := Nat.le_of_dvd hN hdiv
  have hpos : (0 : ℝ) < ∏ p ∈ P, (p : ℝ) := by
    apply Finset.prod_pos
    intro p hpP
    exact_mod_cast (hp p hpP).1.pos
  have hle' : (∏ p ∈ P, (p : ℝ)) ≤ (N : ℝ) := by
    have hx : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
    simpa only [Nat.cast_prod] using hx
  have hlog := Real.log_le_log hpos hle'
  rw [Real.log_prod (s := P) (f := fun p : ℕ => (p : ℝ)) (fun p hpP => ne_of_gt (show (0 : ℝ) < p by
    exact_mod_cast (hp p hpP).1.pos))] at hlog
  exact hlog

/-- The large-prime part of the logarithmic derivative budget is bounded by
log N divided by the cutoff. -/
theorem sum_log_prime_divisors_div_tail (N : ℕ) (hN : 0 < N) (P : Finset ℕ)
    (B : ℝ) (hB : 0 < B)
    (hp : ∀ p ∈ P, p.Prime ∧ p ∣ N ∧ B ≤ (p : ℝ)) :
    ∑ p ∈ P, Real.log (p : ℝ) / p ≤ Real.log N / B := by
  have hlog := sum_log_prime_divisors_le N hN P (fun p hpP => ⟨(hp p hpP).1, (hp p hpP).2.1⟩)
  calc
    _ ≤ ∑ p ∈ P, Real.log (p : ℝ) / B := by
      apply Finset.sum_le_sum
      intro p hpP
      apply div_le_div_of_nonneg_left _ hB (hp p hpP).2.2
      apply Real.log_nonneg
      exact_mod_cast (hp p hpP).1.one_le
    _ = (∑ p ∈ P, Real.log (p : ℝ)) / B := by rw [Finset.sum_div]
    _ ≤ Real.log N / B := div_le_div_of_nonneg_right hlog hB.le

#print axioms sum_log_prime_divisors_le
#print axioms sum_log_prime_divisors_div_tail
end PrimeShifts
