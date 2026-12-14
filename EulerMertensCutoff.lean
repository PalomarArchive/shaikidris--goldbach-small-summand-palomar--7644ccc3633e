module
public import EulerProductSplit
public import ShiftPNT.IEANTN.Mertens
@[expose] public section

namespace PrimeShifts
open Finset

/-- The pinned Mertens theorem supplies a uniform upper bound for the
reciprocal sum over every set of primes below a cutoff. -/
theorem small_prime_reciprocal_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℕ) (P : Finset ℕ), 2 ≤ K →
      (∀ p ∈ P, p.Prime ∧ p ≤ K) →
      (∑ p ∈ P, 1 / (p : ℝ)) ≤ Real.log (Real.log K) + C := by
  classical
  obtain ⟨C, hC⟩ := Mertens.sum_prime_div_eq_log_log
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro K P hK hp
  have hKreal : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hm := hC (K : ℝ) hKreal
  simp only [Nat.floor_natCast] at hm
  have hmain : (∑ p ∈ Finset.Ioc 0 K with p.Prime, 1 / (p : ℝ)) ≤
      Real.log (Real.log K) + max C 0 := by
    have ha := le_abs_self ((∑ p ∈ Finset.Ioc 0 K with p.Prime, 1 / (p : ℝ)) - Real.log (Real.log K))
    linarith [le_max_left C 0]
  apply (show (∑ p ∈ P, 1 / (p : ℝ)) ≤
      ∑ p ∈ Finset.Ioc 0 K with p.Prime, 1 / (p : ℝ) from ?_).trans hmain
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hpP
    have hh := hp p hpP
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hh.1.pos, hh.2⟩, hh.1⟩
  · intro p _ _
    positivity

/-- The same Mertens input also controls the logarithmically weighted
small-prime sum, with a harmless extra logarithm. -/
theorem small_prime_logarithmic_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℕ) (P : Finset ℕ), 2 ≤ K →
      (∀ p ∈ P, p.Prime ∧ p ≤ K) →
      (∑ p ∈ P, Real.log p / p) ≤
        Real.log K * (Real.log (Real.log K) + C) := by
  obtain ⟨C, hC, hc⟩ := small_prime_reciprocal_bound
  refine ⟨C, hC, ?_⟩
  intro K P hK hp
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast (show 1 ≤ K by omega))
  calc
    _ ≤ ∑ p ∈ P, Real.log K * (1 / (p : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hpP
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (hp p hpP).1.pos
      have hpK : (p : ℝ) ≤ K := by exact_mod_cast (hp p hpP).2
      have hl := Real.log_le_log hp0 hpK
      simpa only [div_eq_mul_inv, one_div, one_mul] using div_le_div_of_nonneg_right hl hp0.le
    _ = Real.log K * ∑ p ∈ P, 1 / (p : ℝ) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hc K P hK hp) hlogK

#print axioms small_prime_reciprocal_bound
#print axioms small_prime_logarithmic_bound
end PrimeShifts
