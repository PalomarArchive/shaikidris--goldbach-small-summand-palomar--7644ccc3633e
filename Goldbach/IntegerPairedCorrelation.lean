module
public import MomentPairSupport
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- Unweighted integer-source divisor correlation. -/
noncomputable def integerDivisorCorrelation {m : ℕ} (P : Finset ℕ)
    (T : Finset (Fin m → ℕ)) (h : Fin m → ℤ) (f : (Fin m → ℕ) → ℝ) : ℝ :=
  ∑ n ∈ P, ∑ d ∈ T.filter (fun d => correlationCompatible h d n), divisorCoefficient f d

/-- Each product of the two concrete divisor sums is the single divisor
correlation on concatenated tuples. -/
theorem integerDivisorCorrelation_paired {j k : ℕ} (P : Finset ℕ)
    (T : Finset (Fin j → ℕ)) (U : Finset (Fin k → ℕ))
    (h : Fin j → ℤ) (g : Fin k → ℤ)
    (A : (Fin j → ℕ) → ℝ) (B : (Fin k → ℕ) → ℝ) :
    integerDivisorCorrelation P (pairedCorrelationTuples T U) (Fin.append h g)
      (fun z => A (fun i => z (Fin.castAdd k i)) * B (fun i => z (Fin.natAdd j i))) =
    ∑ n ∈ P,
      ((∑ d ∈ T.filter (correlationCompatible h · n), divisorCoefficient A d) *
       (∑ e ∈ U.filter (correlationCompatible g · n), divisorCoefficient B e)) := by
  classical
  unfold integerDivisorCorrelation pairedCorrelationTuples
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.filter_image]
  have hf : (T.product U).filter
      (fun q => correlationCompatible (Fin.append h g) (Fin.append q.1 q.2) n) =
      (T.filter (correlationCompatible h · n)).product (U.filter (correlationCompatible g · n)) := by
    ext q
    simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product, correlationCompatible_append]
    tauto
  rw [hf, Finset.sum_image]
  · rw [Finset.product_eq_sprod, Finset.sum_product]
    simp_rw [divisorCoefficient_append, ← Finset.mul_sum, ← Finset.sum_mul]
  · intro x hx y hy heq
    exact append_divisor_tuples_injective j k heq


theorem integer_paired_correlation_eq_combined_cutoff {j k N M : ℕ}
    (P : Finset ℕ) (h : Fin j → ℤ) (g : Fin k → ℤ)
    (A : (Fin j → ℕ) → ℝ) (B : (Fin k → ℕ) → ℝ)
    (hA : ∀ d, N < ∏ i, d i → A d = 0)
    (hB : ∀ d, M < ∏ i, d i → B d = 0) :
    integerDivisorCorrelation P
      (pairedCorrelationTuples (boundedCorrelationTuples j N) (boundedCorrelationTuples k M))
      (Fin.append h g)
      (fun z => A (fun i => z (Fin.castAdd k i)) * B (fun i => z (Fin.natAdd j i))) =
    integerDivisorCorrelation P (boundedCorrelationTuples (j+k) (N*M)) (Fin.append h g)
      (fun z => A (fun i => z (Fin.castAdd k i)) * B (fun i => z (Fin.natAdd j i))) := by
  classical
  unfold integerDivisorCorrelation
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_subset
  · intro z hz
    have hz' := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨pairedCorrelationTuples_product_cutoff hz'.1, hz'.2⟩
  · intro z hz hnot
    obtain ⟨hzmem,hcompat⟩ := Finset.mem_filter.mp hz
    have hsf := ((mem_bounded_correlation_iff z).mp hzmem).1
    let d : Fin j → ℕ := fun i => z (Fin.castAdd k i)
    let e : Fin k → ℕ := fun i => z (Fin.natAdd j i)
    have hsd : ∀ i, Squarefree (d i) := fun i => hsf (Fin.castAdd k i)
    have hse : ∀ i, Squarefree (e i) := fun i => hsf (Fin.natAdd j i)
    by_cases hd : (∏ i, d i) ≤ N
    · have he : M < ∏ i, e i := by
        apply lt_of_not_ge
        intro he'
        apply hnot
        apply Finset.mem_filter.mpr
        refine ⟨(mem_pairedCorrelationTuples_iff _ _ z).mpr ?_, hcompat⟩
        exact ⟨(mem_bounded_correlation_iff d).mpr ⟨hsd,hd⟩,
          (mem_bounded_correlation_iff e).mpr ⟨hse,he'⟩⟩
      simp [divisorCoefficient, hB e he, e]
    · have hd' : N < ∏ i, d i := lt_of_not_ge hd
      simp [divisorCoefficient, hA d hd', d]


#print axioms integer_paired_correlation_eq_combined_cutoff
#print axioms integerDivisorCorrelation_paired
end GoldbachEvenClasses
