module
public import EulerPrimorialComplete
public import EulerExceptionalSums
@[expose] public section

namespace PrimeShifts
open Finset

/-- Adding any selected primes below the cutoff to the discriminant's
exceptional set preserves the same reciprocal and logarithmic sum bounds. -/
theorem paperDiscriminant_primorial_sums (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : Fin m → ℤ) (D : ℤ) (K : ℕ) (S : Finset ℕ),
      1 ≤ D → (∀ i, |h i| ≤ D) → 2 ≤ K →
      (∀ p ∈ S, p.Prime ∧ p ≤ K) →
      let P := (paperDiscriminant h).natAbs.primeFactors ∪ S
      (∑ p ∈ P, 1 / (p : ℝ)) ≤ Real.log (Real.log K) + C +
        (((m + 1)^2 : ℕ) * Real.log (2 * (D : ℝ)) / K) / Real.log K ∧
      (∑ p ∈ P, Real.log p / p) ≤
        Real.log K * (Real.log (Real.log K) + C) +
          (((m + 1)^2 : ℕ) * Real.log (2 * (D : ℝ)) / K) := by
  classical
  obtain ⟨C1, hC1, hsmall1⟩ := small_prime_reciprocal_bound
  obtain ⟨C2, hC2, hsmall2⟩ := small_prime_logarithmic_bound
  let C := max C1 C2
  refine ⟨C, hC1.trans (le_max_left _ _), ?_⟩
  intro h D K S hD hh hK hS
  let P := (paperDiscriminant h).natAbs.primeFactors ∪ S
  let Lo := P.filter (fun p => p ≤ K)
  let Hi := P.filter (fun p => ¬p ≤ K)
  have hlo (p : ℕ) (hp : p ∈ Lo) : p.Prime ∧ p ≤ K := by
    have hp' := Finset.mem_filter.mp hp
    have hprime : p.Prime := by
      rcases Finset.mem_union.mp hp'.1 with hd | hs
      · exact (Nat.mem_primeFactors.mp hd).1
      · exact (hS p hs).1
    exact ⟨hprime, hp'.2⟩
  have hhi (p : ℕ) (hp : p ∈ Hi) : p.Prime ∧ K < p := by
    have hp' := Finset.mem_filter.mp hp
    have hnot := lt_of_not_ge hp'.2
    have hd : p ∈ (paperDiscriminant h).natAbs.primeFactors := by
      rcases Finset.mem_union.mp hp'.1 with hd | hs
      · exact hd
      · exact False.elim ((not_le_of_gt hnot) (hS p hs).2)
    exact ⟨(Nat.mem_primeFactors.mp hd).1, hnot⟩
  have htail (p : ℕ) (hp : p ∈ Hi) : p.Prime ∧ (p : ℤ) ∣ paperDiscriminant h ∧ (K : ℝ) ≤ p := by
    have hp' := Finset.mem_filter.mp hp
    have hh' := hhi p hp
    have hd : p ∈ (paperDiscriminant h).natAbs.primeFactors := by
      rcases Finset.mem_union.mp hp'.1 with hd | hs
      · exact hd
      · exact False.elim ((not_le_of_gt hh'.2) (hS p hs).2)
    refine ⟨hh'.1, (mem_paperExceptionalPrimes_iff h p).mp hd |>.2, ?_⟩
    exact_mod_cast (le_of_lt hh'.2)
  have hK0 : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hlogK : 0 < Real.log K := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  let Tail : ℝ := ((m + 1)^2 : ℕ) * Real.log (2 * (D : ℝ)) / K
  have hlarge : (∑ p ∈ Hi, Real.log p / p) ≤ Tail :=
    paperDiscriminant_large_prime_tail m h D hD hh Hi K hK0 htail
  have hsmallRec := hsmall1 K Lo hK hlo
  have hsmallLog := hsmall2 K Lo hK hlo
  have hlargeRec : (∑ p ∈ Hi, 1 / (p : ℝ)) ≤ Tail / Real.log K :=
    (high_prime_reciprocal_le_logarithmic K hK Hi hhi).trans
      (div_le_div_of_nonneg_right hlarge hlogK.le)
  have hsplitRec := Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ K) (fun p => 1 / (p : ℝ))
  have hsplitLog := Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ K) (fun p => Real.log p / p)
  change (∑ p ∈ Lo, 1 / (p : ℝ)) + (∑ p ∈ Hi, 1 / (p : ℝ)) = _ at hsplitRec
  change (∑ p ∈ Lo, Real.log p / p) + (∑ p ∈ Hi, Real.log p / p) = _ at hsplitLog
  constructor
  · change (∑ p ∈ P, 1 / (p : ℝ)) ≤ _
    rw [← hsplitRec]
    dsimp [C, Tail]
    linarith [le_max_left C1 C2]
  · change (∑ p ∈ P, Real.log p / p) ≤ _
    rw [← hsplitLog]
    have hhC := mul_le_mul_of_nonneg_left (le_max_right C1 C2) hlogK.le
    dsimp [C, Tail]
    nlinarith

#print axioms paperDiscriminant_primorial_sums
end PrimeShifts
