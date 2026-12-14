module
public import MomentTupleReindex
@[expose] public section
namespace PrimeShifts
open Finset

/-- Appending a divisor-one coordinate preserves exactly all prior
compatibility conditions. -/
theorem correlation_compatible_snoc_one {m : ℕ}
    (h : Fin (m+1) → ℤ) (d : Fin m → ℕ) (n : ℕ) :
    correlationCompatible h (Fin.snoc d 1) n ↔ correlationCompatible (Fin.init h) d n := by
  constructor
  · intro hh i
    have hi := hh i.castSucc
    simpa [correlationCompatible, Fin.init] using hi
  · intro hh i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp
    · have hi := hh k
      simpa [correlationCompatible, Fin.init] using hi

/-- On a prime final target above the cutoff, the full compatible
Möbius-weighted divisor tuple sum is exactly the smaller-dimensional sum
whose test is evaluated with final divisor one. -/
theorem compatible_prime_target_divisor_deletion {m N p n : ℕ}
    (h : Fin (m+1) → ℤ) (hp : p.Prime) (hcut : N < p)
    (htarget : (n:ℤ) + h (Fin.last m) = (p:ℤ))
    (A : (Fin (m+1) → ℕ) → ℝ) :
    (∑ d ∈ (boundedCorrelationTuples (m+1) N).filter (correlationCompatible h · n),
      divisorCoefficient A d) =
    ∑ d ∈ (boundedCorrelationTuples m N).filter (correlationCompatible (Fin.init h) · n),
      divisorCoefficient (fun e => A (Fin.snoc e 1)) d := by
  classical
  have hsubset : ∀ d ∈ boundedCorrelationTuples (m+1) N,
      correlationCompatible h d n → d (Fin.last m) = 1 := by
    intro d hd hc
    have hdivz := hc (Fin.last m)
    rw [htarget] at hdivz
    have hdiv : d (Fin.last m) ∣ p := Int.natCast_dvd_natCast.mp hdivz
    exact prime_target_small_divisor p _ N hp hcut
      (bounded_correlation_coordinate_le d hd (Fin.last m)) hdiv
  have hfilter : (boundedCorrelationTuples (m+1) N).filter (correlationCompatible h · n) =
      ((boundedCorrelationTuples (m+1) N).filter (fun d => d (Fin.last m) = 1)).filter
        (correlationCompatible h · n) := by
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hd,hc⟩
      exact ⟨⟨hd,hsubset d hd hc⟩,hc⟩
    · rintro ⟨⟨hd,_⟩,hc⟩
      exact ⟨hd,hc⟩
  rw [hfilter, Finset.sum_filter, bounded_correlation_last_one_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hc : correlationCompatible (Fin.init h) d n
  · have hh := (correlation_compatible_snoc_one h d n).mpr hc
    simp only [hh,hc,ite_true]
    exact divisor_coefficient_snoc_one A d
  · have hh : ¬ correlationCompatible h (Fin.snoc d 1) n := by
      simpa only [correlation_compatible_snoc_one] using hc
    simp [hh,hc]

#print axioms correlation_compatible_snoc_one
#print axioms compatible_prime_target_divisor_deletion
end PrimeShifts
