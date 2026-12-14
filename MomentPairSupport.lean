module
public import MomentPairBudget
@[expose] public section
namespace PrimeShifts
open Finset

/-- Membership in the concatenated family is exactly membership of both
coordinate blocks in their respective divisor families. -/
theorem mem_pairedCorrelationTuples_iff {j k : ℕ}
    (T : Finset (Fin j → ℕ)) (U : Finset (Fin k → ℕ)) (z : Fin (j+k) → ℕ) :
    z ∈ pairedCorrelationTuples T U ↔
      (fun i => z (Fin.castAdd k i)) ∈ T ∧ (fun i => z (Fin.natAdd j i)) ∈ U := by
  classical
  constructor
  · intro hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    have hq' := Finset.mem_product.mp hq
    simpa using hq'
  · rintro ⟨hl,hr⟩
    apply Finset.mem_image.mpr
    refine ⟨(fun i => z (Fin.castAdd k i), fun i => z (Fin.natAdd j i)), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hl,hr⟩
    · exact Fin.append_castAdd_natAdd

/-- The paired correlation and the full combined-cutoff correlation agree
when each block test vanishes beyond its own product cutoff. -/
theorem paired_correlation_eq_combined_cutoff {j k N M : ℕ}
    (P : Finset ℕ) (h : Fin j → ℤ) (g : Fin k → ℤ)
    (A : (Fin j → ℕ) → ℝ) (B : (Fin k → ℕ) → ℝ)
    (hA : ∀ d, N < ∏ i, d i → A d = 0)
    (hB : ∀ d, M < ∏ i, d i → B d = 0) :
    divisorCorrelation P
      (pairedCorrelationTuples (boundedCorrelationTuples j N) (boundedCorrelationTuples k M))
      (Fin.append h g)
      (fun z => A (fun i => z (Fin.castAdd k i)) * B (fun i => z (Fin.natAdd j i))) =
    divisorCorrelation P (boundedCorrelationTuples (j+k) (N*M)) (Fin.append h g)
      (fun z => A (fun i => z (Fin.castAdd k i)) * B (fun i => z (Fin.natAdd j i))) := by
  classical
  unfold divisorCorrelation
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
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

#print axioms mem_pairedCorrelationTuples_iff
#print axioms paired_correlation_eq_combined_cutoff
end PrimeShifts
