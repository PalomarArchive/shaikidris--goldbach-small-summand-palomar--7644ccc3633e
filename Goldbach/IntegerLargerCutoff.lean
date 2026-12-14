module
public import Goldbach.IntegerPairedCorrelation
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

theorem integer_paired_correlation_eq_larger_cutoff {j k N M K : ℕ}
    (P : Finset ℕ) (h : Fin j → ℤ) (g : Fin k → ℤ)
    (A : (Fin j → ℕ) → ℝ) (B : (Fin k → ℕ) → ℝ)
    (hNK : N*M ≤ K)
    (hA : ∀ d, N < ∏ i, d i → A d = 0)
    (hB : ∀ d, M < ∏ i, d i → B d = 0) :
    integerDivisorCorrelation P
      (pairedCorrelationTuples (boundedCorrelationTuples j N) (boundedCorrelationTuples k M))
      (Fin.append h g)
      (fun z => A (fun i => z (Fin.castAdd k i)) * B (fun i => z (Fin.natAdd j i))) =
    integerDivisorCorrelation P (boundedCorrelationTuples (j+k) K) (Fin.append h g)
      (fun z => A (fun i => z (Fin.castAdd k i)) * B (fun i => z (Fin.natAdd j i))) := by
  classical
  unfold integerDivisorCorrelation
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_subset
  · intro z hz
    have hz' := Finset.mem_filter.mp hz
    have hsmall := pairedCorrelationTuples_product_cutoff hz'.1
    obtain ⟨hsf,hprod⟩ := (mem_bounded_correlation_iff z).mp hsmall
    exact Finset.mem_filter.mpr ⟨(mem_bounded_correlation_iff z).mpr ⟨hsf,hprod.trans hNK⟩, hz'.2⟩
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



#print axioms integer_paired_correlation_eq_larger_cutoff
end GoldbachEvenClasses
