module
public import SmallRadiusClassMean
public import MomentClassProbability
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Exact reduced-class probability for a single signed shift, factored
at every prime dividing the small primorial, with zero factors retained. -/
theorem single_shift_reduced_probability (K : ℕ) (a : ℤ) :
    (((reducedShiftClasses (primorial K)).filter
      (fun b => shiftGoodInClass (primorial K) b a)).card:ℝ) /
        (Nat.totient (primorial K):ℝ) =
    ∏ p ∈ primeCutoff K,
      ((p - ((occupiedNonzeroResidues (fun _ : Fin 1 => a) p).card + 1) : ℕ):ℝ) /
        ((p-1:ℕ):ℝ) := by
  classical
  have hp : ∀ p ∈ primeCutoff K, p.Prime := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  have h := reducedClass_prime_product_probability (fun _ : Fin 1 => a) (primeCutoff K) hp
  have heq : (∏ p ∈ primeCutoff K, p) = primorial K := rfl
  rw [heq] at h
  simpa using h

/-- A single shift occupies either no nonzero residue or exactly one. -/
theorem single_shift_occupied_count (a : ℤ) (p : ℕ) :
    (occupiedNonzeroResidues (fun _ : Fin 1 => a) p).card =
      if a % (p:ℤ) = 0 then 0 else 1 := by
  classical
  by_cases h : a % (p:ℤ) = 0
  · simp [occupiedNonzeroResidues, shiftValues, h]
  · have hh : (0:ℤ) ≠ a % (p:ℤ) := Ne.symm h
    simp [occupiedNonzeroResidues, shiftValues, h, hh]

/-- Explicit local-factor form, separating shifts divisible by each prime. -/
theorem single_shift_probability_explicit (K : ℕ) (a : ℤ) :
    (((reducedShiftClasses (primorial K)).filter
      (fun b => shiftGoodInClass (primorial K) b a)).card:ℝ) /
        (Nat.totient (primorial K):ℝ) =
    ∏ p ∈ primeCutoff K,
      ((p - ((if a % (p:ℤ) = 0 then 0 else 1) + 1) : ℕ):ℝ) /
        ((p-1:ℕ):ℝ) := by
  simpa only [single_shift_occupied_count] using single_shift_reduced_probability K a

#print axioms single_shift_probability_explicit
#print axioms single_shift_occupied_count
#print axioms single_shift_reduced_probability
end PrimeShifts
