module
public import EulerMertensCutoff
public import EulerDiscriminantSize
@[expose] public section

namespace PrimeShifts
open Finset

/-- Above K≥2, the reciprocal sum is bounded by the logarithmic sum
divided by log K. -/
theorem high_prime_reciprocal_le_logarithmic (K : ℕ) (hK : 2 ≤ K)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ K < p) :
    (∑ p ∈ P, 1 / (p : ℝ)) ≤
      (∑ p ∈ P, Real.log p / p) / Real.log K := by
  have hK' : (1 : ℝ) < K := by exact_mod_cast (show 1 < K by omega)
  have hlogK : 0 < Real.log K := Real.log_pos hK'
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro p hpP
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (hp p hpP).1.pos
  have hKp : (K : ℝ) ≤ p := by exact_mod_cast (le_of_lt (hp p hpP).2)
  have hlog := Real.log_le_log (by linarith : (0 : ℝ) < K) hKp
  apply (le_div_iff₀ hlogK).2
  calc
    _ = Real.log K / p := by ring
    _ ≤ Real.log p / p := div_le_div_of_nonneg_right hlog hp0.le

/-- The two exceptional-prime sums in the complete product bound are
controlled uniformly by Mertens below K and the discriminant above K. -/
theorem paperDiscriminant_exceptional_sums (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : Fin m → ℤ) (D : ℤ) (K : ℕ),
      1 ≤ D → (∀ i, |h i| ≤ D) → 2 ≤ K →
      let P := (paperDiscriminant h).natAbs.primeFactors
      (∑ p ∈ P, 1 / (p : ℝ)) ≤ Real.log (Real.log K) + C +
        (((m + 1)^2 : ℕ) * Real.log (2 * (D : ℝ)) / K) / Real.log K ∧
      (∑ p ∈ P, Real.log p / p) ≤
        Real.log K * (Real.log (Real.log K) + C) +
          (((m + 1)^2 : ℕ) * Real.log (2 * (D : ℝ)) / K) := by
  obtain ⟨C1, hC1, hsmall1⟩ := small_prime_reciprocal_bound
  obtain ⟨C2, hC2, hsmall2⟩ := small_prime_logarithmic_bound
  let C := max C1 C2
  refine ⟨C, hC1.trans (le_max_left _ _), ?_⟩
  intro h D K hD hh hK
  let P := (paperDiscriminant h).natAbs.primeFactors
  let Lo := P.filter (fun p => p ≤ K)
  let Hi := P.filter (fun p => ¬p ≤ K)
  have hlo (p : ℕ) (hp : p ∈ Lo) : p.Prime ∧ p ≤ K := by
    have hp' := Finset.mem_filter.mp hp
    exact ⟨(Nat.mem_primeFactors.mp hp'.1).1, hp'.2⟩
  have hhi (p : ℕ) (hp : p ∈ Hi) : p.Prime ∧ K < p := by
    have hp' := Finset.mem_filter.mp hp
    exact ⟨(Nat.mem_primeFactors.mp hp'.1).1, lt_of_not_ge hp'.2⟩
  have htail (p : ℕ) (hp : p ∈ Hi) : p.Prime ∧ (p : ℤ) ∣ paperDiscriminant h ∧ (K : ℝ) ≤ p := by
    have hp' := hhi p hp
    refine ⟨hp'.1, ?_, ?_⟩
    · exact (mem_paperExceptionalPrimes_iff h p).mp (Finset.mem_filter.mp hp).1 |>.2
    · exact_mod_cast (le_of_lt hp'.2)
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

#print axioms high_prime_reciprocal_le_logarithmic
#print axioms paperDiscriminant_exceptional_sums
end PrimeShifts
