module
public import MomentPrimeDeletion
@[expose] public section
namespace PrimeShifts
open Finset

/-- Reordering all coordinates preserves the actual bounded squarefree divisor
family, including its product cutoff. -/
theorem bounded_correlation_perm_iff {m N : ℕ} (σ : Equiv.Perm (Fin m))
    (d : Fin m → ℕ) :
    (d ∘ σ) ∈ boundedCorrelationTuples m N ↔ d ∈ boundedCorrelationTuples m N := by
  rw [mem_bounded_correlation_iff, mem_bounded_correlation_iff]
  have hs : (∀ i, Squarefree (d (σ i))) ↔ ∀ i, Squarefree (d i) := by
    constructor
    · intro h i
      simpa using h (σ.symm i)
    · intro h i
      exact h (σ i)
  have hp : (∏ i, d (σ i)) = ∏ i, d i := σ.bijective.prod_comp d
  simpa only [Function.comp_apply, hs, hp]

/-- Reordering the shift and divisor coordinates together preserves every
signed divisibility condition. -/
theorem correlation_compatible_perm_iff {m : ℕ} (σ : Equiv.Perm (Fin m))
    (h : Fin m → ℤ) (d : Fin m → ℕ) (n : ℕ) :
    correlationCompatible (h ∘ σ) (d ∘ σ) n ↔ correlationCompatible h d n := by
  constructor
  · intro hh i
    have hi := hh (σ.symm i)
    simpa [correlationCompatible, Function.comp_def] using hi
  · intro hh i
    exact hh (σ i)

/-- The concrete compatible Möbius-weighted divisor sum is invariant under
simultaneous coordinate reordering and transport of its test function. -/
theorem compatible_divisor_sum_perm {m N : ℕ} (σ : Equiv.Perm (Fin m))
    (h : Fin m → ℤ) (n : ℕ) (A : (Fin m → ℕ) → ℝ) :
    (∑ d ∈ (boundedCorrelationTuples m N).filter (correlationCompatible (h ∘ σ) · n),
      divisorCoefficient (fun e => A (e ∘ σ.symm)) d) =
    ∑ d ∈ (boundedCorrelationTuples m N).filter (correlationCompatible h · n),
      divisorCoefficient A d := by
  classical
  symm
  apply Finset.sum_bij (fun d _ => d ∘ σ)
  · intro d hd
    simp only [Finset.mem_filter] at hd ⊢
    exact ⟨(bounded_correlation_perm_iff σ d).mpr hd.1,
      (correlation_compatible_perm_iff σ h d n).mpr hd.2⟩
  · intro d hd e he hde
    funext i
    have hh := congrFun hde (σ.symm i)
    simpa [Function.comp_def] using hh
  · intro e he
    refine ⟨e ∘ σ.symm, ?_, ?_⟩
    · simp only [Finset.mem_filter] at he ⊢
      have h1 := (bounded_correlation_perm_iff σ.symm e).mpr he.1
      have h2 := (correlation_compatible_perm_iff σ.symm (h ∘ σ) e n).mpr he.2
      refine ⟨h1, ?_⟩
      simpa [Function.comp_def] using h2
    · funext i
      simp [Function.comp_def]
  · intro d hd
    unfold divisorCoefficient
    have hp : (∏ i, ((ArithmeticFunction.moebius (d (σ i)) : ℤ) : ℝ)) =
        ∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℝ) := σ.bijective.prod_comp (fun i => ((ArithmeticFunction.moebius (d i) : ℤ) : ℝ))
    simp only [Function.comp_apply, hp]
    congr 1
    apply congrArg A
    funext i
    simp [Function.comp_def]

#print axioms bounded_correlation_perm_iff
#print axioms correlation_compatible_perm_iff
#print axioms compatible_divisor_sum_perm
end PrimeShifts
