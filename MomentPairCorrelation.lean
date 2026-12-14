module
public import MomentSecondExpansion
@[expose] public section
namespace PrimeShifts
open Finset

/-- Appending two divisor tuples is injective, including empty blocks. -/
theorem append_divisor_tuples_injective (j k : ℕ) :
    Function.Injective (fun q : (Fin j → ℕ) × (Fin k → ℕ) => Fin.append q.1 q.2) := by
  intro a b hab
  apply Prod.ext
  · funext i
    have hi := congrFun hab (Fin.castAdd k i)
    simpa using hi
  · funext i
    have hi := congrFun hab (Fin.natAdd j i)
    simpa using hi

/-- A concatenated correlation imposes exactly the two original sets of
signed divisibility conditions, even when shifts repeat between blocks. -/
theorem correlationCompatible_append {j k : ℕ} (h : Fin j → ℤ) (g : Fin k → ℤ)
    (d : Fin j → ℕ) (e : Fin k → ℕ) (n : ℕ) :
    correlationCompatible (Fin.append h g) (Fin.append d e) n ↔
      correlationCompatible h d n ∧ correlationCompatible g e n := by
  unfold correlationCompatible
  rw [Fin.forall_fin_add]
  simp only [Fin.append_left, Fin.append_right]

/-- Möbius coefficients factor under concatenation of the test functions. -/
theorem divisorCoefficient_append {j k : ℕ}
    (A : (Fin j → ℕ) → ℝ) (B : (Fin k → ℕ) → ℝ)
    (d : Fin j → ℕ) (e : Fin k → ℕ) :
    divisorCoefficient (fun z : Fin (j+k) → ℕ =>
      A (fun i => z (Fin.castAdd k i)) * B (fun i => z (Fin.natAdd j i)))
      (Fin.append d e) = divisorCoefficient A d * divisorCoefficient B e := by
  unfold divisorCoefficient
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  ring

/-- The actual combined tuple family corresponding to two finite families. -/
noncomputable def pairedCorrelationTuples {j k : ℕ}
    (T : Finset (Fin j → ℕ)) (U : Finset (Fin k → ℕ)) : Finset (Fin (j+k) → ℕ) :=
  (T.product U).image (fun q => Fin.append q.1 q.2)

/-- Each product of the two concrete divisor sums is the single divisor
correlation on concatenated tuples. -/
theorem divisorCorrelation_paired {j k : ℕ} (P : Finset ℕ)
    (T : Finset (Fin j → ℕ)) (U : Finset (Fin k → ℕ))
    (h : Fin j → ℤ) (g : Fin k → ℤ)
    (A : (Fin j → ℕ) → ℝ) (B : (Fin k → ℕ) → ℝ) :
    divisorCorrelation P (pairedCorrelationTuples T U) (Fin.append h g)
      (fun z => A (fun i => z (Fin.castAdd k i)) * B (fun i => z (Fin.natAdd j i))) =
    ∑ n ∈ P, Real.log n *
      ((∑ d ∈ T.filter (correlationCompatible h · n), divisorCoefficient A d) *
       (∑ e ∈ U.filter (correlationCompatible g · n), divisorCoefficient B e)) := by
  classical
  unfold divisorCorrelation pairedCorrelationTuples
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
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

#print axioms append_divisor_tuples_injective
#print axioms correlationCompatible_append
#print axioms divisorCoefficient_append
#print axioms divisorCorrelation_paired
end PrimeShifts
