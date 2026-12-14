module
public import MomentSubsetPairing
public import CorrelationFiniteSupport
@[expose] public section
namespace PrimeShifts
open Finset

/-- Each coordinate of a bounded correlation tuple is at most its product
cutoff. -/
theorem bounded_correlation_coordinate_le {m N : ℕ}
    (d : Fin m → ℕ) (hd : d ∈ boundedCorrelationTuples m N) (i : Fin m) : d i ≤ N := by
  have hp : d ∈ Fintype.piFinset (fun _ : Fin m => Finset.range (N+1)) :=
    (Finset.mem_filter.mp (show d ∈ supportedDivisorTuples _ N from hd)).1
  have hi := (Fintype.mem_piFinset.mp hp) i
  have hh := Finset.mem_range.mp hi
  omega

/-- In the actual bounded tuple family, a coordinate dividing a prime target
larger than the cutoff is exactly one. -/
theorem bounded_correlation_prime_coordinate_filter {m N p : ℕ}
    (i : Fin m) (hp : p.Prime) (hcut : N < p) :
    (boundedCorrelationTuples m N).filter (fun d => d i ∣ p) =
      (boundedCorrelationTuples m N).filter (fun d => d i = 1) := by
  classical
  ext d
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hd,hdiv⟩
    exact ⟨hd,prime_target_small_divisor p (d i) N hp hcut
      (bounded_correlation_coordinate_le d hd i) hdiv⟩
  · rintro ⟨hd,heq⟩
    exact ⟨hd,by simp [heq]⟩

/-- The actual finite Möbius-weighted tuple sum reduces to the
coordinate-one slice whenever its corresponding target is a large prime. -/
theorem bounded_correlation_prime_coordinate_sum {m N p : ℕ}
    (i : Fin m) (hp : p.Prime) (hcut : N < p)
    (A : (Fin m → ℕ) → ℝ) :
    (∑ d ∈ (boundedCorrelationTuples m N).filter (fun d => d i ∣ p),
      divisorCoefficient A d) =
      ∑ d ∈ (boundedCorrelationTuples m N).filter (fun d => d i = 1),
        divisorCoefficient A d := by
  rw [bounded_correlation_prime_coordinate_filter i hp hcut]

#print axioms bounded_correlation_coordinate_le
#print axioms bounded_correlation_prime_coordinate_filter
#print axioms bounded_correlation_prime_coordinate_sum
end PrimeShifts
