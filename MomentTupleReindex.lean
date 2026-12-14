module
public import MomentPrimeTuple
@[expose] public section
namespace PrimeShifts
open Finset
open scoped ArithmeticFunction.Moebius

/-- Squarefree positive tuples lie in the bounded tuple family precisely
when their product obeys the cutoff. -/
theorem mem_bounded_correlation_iff {m N : ℕ} (d : Fin m → ℕ) :
    d ∈ boundedCorrelationTuples m N ↔
      (∀ i, Squarefree (d i)) ∧ (∏ i, d i) ≤ N := by
  classical
  constructor
  · intro hd
    exact (Finset.mem_filter.mp (show d ∈ supportedDivisorTuples _ N from hd)).2
  · rintro ⟨hsf,hprod⟩
    change d ∈ supportedDivisorTuples (Fintype.piFinset (fun _ : Fin m => range (N+1))) N
    apply Finset.mem_filter.mpr
    refine ⟨?_,hsf,hprod⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Finset.mem_range.mpr
    have hh : d i ≤ ∏ i, d i := Finset.single_le_prod
      (fun i hi => Nat.one_le_iff_ne_zero.mpr (hsf i).ne_zero) (Finset.mem_univ i)
    omega

/-- Appending the divisor one preserves precisely the bounded-tuple condition. -/
theorem bounded_correlation_snoc_one_iff {m N : ℕ} (d : Fin m → ℕ) :
    Fin.snoc d 1 ∈ boundedCorrelationTuples (m+1) N ↔ d ∈ boundedCorrelationTuples m N := by
  classical
  rw [mem_bounded_correlation_iff, mem_bounded_correlation_iff]
  have hs : (∀ i : Fin (m+1), Squarefree (@Fin.snoc m (fun _ => ℕ) d 1 i)) ↔ ∀ i, Squarefree (d i) := by
    constructor
    · intro h i
      simpa using h i.castSucc
    · intro h i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simp
      · simpa using h k
  have hp : (∏ i : Fin (m+1), Fin.snoc d 1 i) = ∏ i, d i := by
    rw [Fin.prod_univ_castSucc]
    simp
  rw [hs,hp]

/-- The last-coordinate-one slice is exactly the image of the smaller
bounded family under appending one. -/
theorem bounded_correlation_last_one_image (m N : ℕ) :
    (boundedCorrelationTuples (m+1) N).filter (fun d => d (Fin.last m) = 1) =
      (boundedCorrelationTuples m N).image (fun d => Fin.snoc d 1) := by
  classical
  ext d
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨hd,hlast⟩
    refine ⟨Fin.init d, ?_, ?_⟩
    · apply (bounded_correlation_snoc_one_iff (Fin.init d)).mp
      have heq : Fin.snoc (Fin.init d) 1 = d := by
        simpa only [hlast] using (Fin.snoc_init_self d)
      rw [heq]
      exact hd
    · simpa [hlast] using Fin.snoc_init_self d
  · rintro ⟨e,he,rfl⟩
    exact ⟨(bounded_correlation_snoc_one_iff e).mpr he, by simp⟩

/-- Reindex a weighted slice by deleting the final coordinate. -/
theorem bounded_correlation_last_one_sum (m N : ℕ)
    (A : (Fin (m+1) → ℕ) → ℝ) :
    (∑ d ∈ (boundedCorrelationTuples (m+1) N).filter (fun d => d (Fin.last m) = 1), A d) =
      ∑ d ∈ boundedCorrelationTuples m N, A (Fin.snoc d 1) := by
  classical
  rw [bounded_correlation_last_one_image, Finset.sum_image]
  intro a ha b hb hab
  have hh := congrArg Fin.init hab
  simpa using hh

/-- Appending divisor one leaves the Möbius product unchanged and evaluates
the test function on the coordinate-one face. -/
theorem divisor_coefficient_snoc_one {m : ℕ}
    (A : (Fin (m+1) → ℕ) → ℝ) (d : Fin m → ℕ) :
    divisorCoefficient A (Fin.snoc d 1) =
      divisorCoefficient (fun e => A (Fin.snoc e 1)) d := by
  unfold divisorCoefficient
  rw [Fin.prod_univ_castSucc]
  simp

/-- On a large prime target the actual Möbius-weighted tuple sum equals
the smaller-dimensional divisor sum evaluated on the coordinate-one face. -/
theorem prime_target_divisor_tuple_reindex {m N p : ℕ}
    (hp : p.Prime) (hcut : N < p) (A : (Fin (m+1) → ℕ) → ℝ) :
    (∑ d ∈ (boundedCorrelationTuples (m+1) N).filter (fun d => d (Fin.last m) ∣ p),
      divisorCoefficient A d) =
    ∑ d ∈ boundedCorrelationTuples m N,
      divisorCoefficient (fun e => A (Fin.snoc e 1)) d := by
  rw [bounded_correlation_prime_coordinate_filter (Fin.last m) hp hcut,
    bounded_correlation_last_one_sum]
  apply sum_congr rfl
  intro d hd
  exact divisor_coefficient_snoc_one A d

#print axioms prime_target_divisor_tuple_reindex
#print axioms divisor_coefficient_snoc_one
#print axioms bounded_correlation_last_one_sum
#print axioms bounded_correlation_last_one_image
#print axioms bounded_correlation_snoc_one_iff
#print axioms mem_bounded_correlation_iff
end PrimeShifts
