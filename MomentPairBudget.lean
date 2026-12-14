module
public import MomentSecondCorrelation
@[expose] public section
namespace PrimeShifts
open Finset

/-- Concatenating bounded squarefree tuple families gives squarefree tuples
whose product is bounded by the product of the two cutoffs. -/
theorem pairedCorrelationTuples_product_cutoff {j k N M : ℕ} :
    pairedCorrelationTuples (boundedCorrelationTuples j N) (boundedCorrelationTuples k M) ⊆
      boundedCorrelationTuples (j+k) (N*M) := by
  classical
  intro z hz
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
  have hq' : q.1 ∈ boundedCorrelationTuples j N ∧ q.2 ∈ boundedCorrelationTuples k M :=
    Finset.mem_product.mp hq
  obtain ⟨hsf,hprod⟩ := (mem_bounded_correlation_iff q.1).mp hq'.1
  obtain ⟨htf,htprod⟩ := (mem_bounded_correlation_iff q.2).mp hq'.2
  apply (mem_bounded_correlation_iff _).mpr
  constructor
  · rw [Fin.forall_fin_add]
    simp only [Fin.append_left, Fin.append_right]
    exact ⟨hsf,htf⟩
  · rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    exact Nat.mul_le_mul hprod htprod

/-- Every paired tuple has a squarefree correlation modulus bounded by the
product of the two original cutoffs. -/
theorem pairedCorrelationTuples_modulus_cutoff {j k N M : ℕ}
    (z : Fin (j+k) → ℕ)
    (hz : z ∈ pairedCorrelationTuples (boundedCorrelationTuples j N) (boundedCorrelationTuples k M)) :
    correlationModulus z ∈ squarefreeCorrelationModuli (N*M) := by
  have hz' := pairedCorrelationTuples_product_cutoff hz
  obtain ⟨hsf,hprod⟩ := (mem_bounded_correlation_iff z).mp hz'
  exact correlationModulus_mem_cutoff z hsf hprod

#print axioms pairedCorrelationTuples_product_cutoff
#print axioms pairedCorrelationTuples_modulus_cutoff
end PrimeShifts
