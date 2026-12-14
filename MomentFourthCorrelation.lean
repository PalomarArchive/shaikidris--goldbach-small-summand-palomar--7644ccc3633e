module
public import MomentFourthPatterns
@[expose] public section
namespace PrimeShifts
open Finset

/-- The concatenated test for two coordinate blocks. -/
noncomputable def correlationPairTest {j k : ℕ}
    (A : (Fin j → ℕ) → ℝ) (B : (Fin k → ℕ) → ℝ) (z : Fin (j+k) → ℕ) : ℝ :=
  A (fun i => z (Fin.castAdd k i)) * B (fun i => z (Fin.natAdd j i))

/-- At one source, the compatible coefficient sum for concatenated tuple
families factors into the two original sums. -/
theorem paired_compatible_coefficient_sum {j k : ℕ} (n : ℕ)
    (T : Finset (Fin j → ℕ)) (U : Finset (Fin k → ℕ))
    (h : Fin j → ℤ) (g : Fin k → ℤ)
    (A : (Fin j → ℕ) → ℝ) (B : (Fin k → ℕ) → ℝ) :
    (∑ z ∈ (pairedCorrelationTuples T U).filter (correlationCompatible (Fin.append h g) · n),
      divisorCoefficient (correlationPairTest A B) z) =
      (∑ d ∈ T.filter (correlationCompatible h · n), divisorCoefficient A d) *
      (∑ e ∈ U.filter (correlationCompatible g · n), divisorCoefficient B e) := by
  classical
  unfold correlationPairTest pairedCorrelationTuples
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

/-- Four divisor sums are one correlation over nested concatenated tuples;
repeated shifts and empty blocks are retained exactly. -/
theorem divisorCorrelation_four_blocks {j k l m : ℕ} (P : Finset ℕ)
    (T : Finset (Fin j → ℕ)) (U : Finset (Fin k → ℕ))
    (V : Finset (Fin l → ℕ)) (W : Finset (Fin m → ℕ))
    (h : Fin j → ℤ) (g : Fin k → ℤ) (i : Fin l → ℤ) (q : Fin m → ℤ)
    (A : (Fin j → ℕ) → ℝ) (B : (Fin k → ℕ) → ℝ)
    (C : (Fin l → ℕ) → ℝ) (D : (Fin m → ℕ) → ℝ) :
    divisorCorrelation P (pairedCorrelationTuples (pairedCorrelationTuples T U) (pairedCorrelationTuples V W))
      (Fin.append (Fin.append h g) (Fin.append i q))
      (correlationPairTest (correlationPairTest A B) (correlationPairTest C D)) =
    ∑ n ∈ P, Real.log n *
      ((∑ d ∈ T.filter (correlationCompatible h · n), divisorCoefficient A d) *
       (∑ e ∈ U.filter (correlationCompatible g · n), divisorCoefficient B e) *
       (∑ v ∈ V.filter (correlationCompatible i · n), divisorCoefficient C v) *
       (∑ w ∈ W.filter (correlationCompatible q · n), divisorCoefficient D w)) := by
  unfold divisorCorrelation
  apply Finset.sum_congr rfl
  intro n hn
  rw [paired_compatible_coefficient_sum, paired_compatible_coefficient_sum, paired_compatible_coefficient_sum]
  ring

/-- Concatenation preserves a product cutoff for arbitrary subfamilies of
bounded squarefree tuples. -/
theorem paired_subfamilies_product_cutoff {j k N M : ℕ}
    (T : Finset (Fin j → ℕ)) (U : Finset (Fin k → ℕ))
    (hT : T ⊆ boundedCorrelationTuples j N) (hU : U ⊆ boundedCorrelationTuples k M) :
    pairedCorrelationTuples T U ⊆ boundedCorrelationTuples (j+k) (N*M) := by
  intro z hz
  apply pairedCorrelationTuples_product_cutoff
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
  have ⟨ht,hu⟩ := Finset.mem_product.mp hq
  exact Finset.mem_image.mpr ⟨q,Finset.mem_product.mpr ⟨hT ht,hU hu⟩,rfl⟩

/-- The four-block tuple family has combined cutoff N⁴. -/
theorem four_blocks_product_cutoff {j k l m N : ℕ} :
    pairedCorrelationTuples
      (pairedCorrelationTuples (boundedCorrelationTuples j N) (boundedCorrelationTuples k N))
      (pairedCorrelationTuples (boundedCorrelationTuples l N) (boundedCorrelationTuples m N)) ⊆
      boundedCorrelationTuples ((j+k)+(l+m)) (N^4) := by
  have h := paired_subfamilies_product_cutoff
    (pairedCorrelationTuples (boundedCorrelationTuples j N) (boundedCorrelationTuples k N))
    (pairedCorrelationTuples (boundedCorrelationTuples l N) (boundedCorrelationTuples m N))
    (pairedCorrelationTuples_product_cutoff : _ ⊆ boundedCorrelationTuples (j+k) (N*N))
    (pairedCorrelationTuples_product_cutoff : _ ⊆ boundedCorrelationTuples (l+m) (N*N))
  have hpow : N*N*(N*N) = N^4 := by ring
  simpa only [hpow] using h

/-- The concrete fourth moment is a sum of four-block divisor correlations,
with a common cutoff N⁴ for their combined tuple families. -/
theorem log_fourth_moment_eq_correlations {N M : ℕ}
    (P : Finset ℕ) (J : Finset ℤ) (w χ : ℝ → ℝ) (L ρ : ℝ)
    (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N)
    (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (hnz : ∀ n ∈ P, ∀ a ∈ J, (n:ℤ)+a ≠ 0) :
    (∑ n ∈ P, Real.log n * (fullSimplexDivisorWeight n M w χ L J)^4) =
      ∑ S ∈ J.powerset, ∑ T ∈ J.powerset, ∑ U ∈ J.powerset, ∑ V ∈ J.powerset,
        divisorCorrelation P
          (pairedCorrelationTuples
            (pairedCorrelationTuples (boundedCorrelationTuples S.card N) (boundedCorrelationTuples T.card N))
            (pairedCorrelationTuples (boundedCorrelationTuples U.card N) (boundedCorrelationTuples V.card N)))
          (Fin.append (Fin.append (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl))
            (Fin.append (U.orderEmbOfFin rfl) (V.orderEmbOfFin rfl)))
          (correlationPairTest
            (correlationPairTest (truncatedCumulativeSimplexTest M w χ L S.card)
              (truncatedCumulativeSimplexTest M w χ L T.card))
            (correlationPairTest (truncatedCumulativeSimplexTest M w χ L U.card)
              (truncatedCumulativeSimplexTest M w χ L V.card))) := by
  classical
  rw [log_fourth_moment_subset_expansion P J w χ L ρ hL hN hχ hnz]
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro T hT
  apply Finset.sum_congr rfl
  intro U hU
  apply Finset.sum_congr rfl
  intro V hV
  rw [divisorCorrelation_four_blocks]
  apply Finset.sum_congr rfl
  intro n hn
  rfl

#print axioms log_fourth_moment_eq_correlations

#print axioms paired_compatible_coefficient_sum
#print axioms divisorCorrelation_four_blocks
#print axioms paired_subfamilies_product_cutoff
#print axioms four_blocks_product_cutoff
end PrimeShifts
