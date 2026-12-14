module
public import MomentFourthCorrelation
@[expose] public section
namespace PrimeShifts
open Finset

/-- Pointwise version of the two-block cutoff replacement. -/
theorem paired_coefficient_sum_eq_combined {j k N M : ℕ} (n : ℕ)
    (h : Fin j → ℤ) (g : Fin k → ℤ)
    (A : (Fin j → ℕ) → ℝ) (B : (Fin k → ℕ) → ℝ)
    (hA : ∀ d, N < ∏ i, d i → A d = 0)
    (hB : ∀ d, M < ∏ i, d i → B d = 0) :
    (∑ z ∈ (pairedCorrelationTuples (boundedCorrelationTuples j N) (boundedCorrelationTuples k M)).filter
        (correlationCompatible (Fin.append h g) · n), divisorCoefficient (correlationPairTest A B) z) =
    ∑ z ∈ (boundedCorrelationTuples (j+k) (N*M)).filter
        (correlationCompatible (Fin.append h g) · n), divisorCoefficient (correlationPairTest A B) z := by
  classical
  unfold correlationPairTest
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
        refine ⟨(mem_pairedCorrelationTuples_iff _ _ z).mpr ?_,hcompat⟩
        exact ⟨(mem_bounded_correlation_iff d).mpr ⟨hsd,hd⟩,
          (mem_bounded_correlation_iff e).mpr ⟨hse,he'⟩⟩
      simp [divisorCoefficient, hB e he, e]
    · have hd' : N < ∏ i, d i := lt_of_not_ge hd
      simp [divisorCoefficient, hA d hd', d]

/-- Pairing tests with individual product supports produces a test with the
product of their two support cutoffs. -/
theorem correlation_pair_test_product_support {j k N M : ℕ}
    (A : (Fin j → ℕ) → ℝ) (B : (Fin k → ℕ) → ℝ)
    (hA : ∀ d, N < ∏ i, d i → A d = 0)
    (hB : ∀ d, M < ∏ i, d i → B d = 0)
    (z : Fin (j+k) → ℕ) (hz : N*M < ∏ i, z i) :
    correlationPairTest A B z = 0 := by
  let d : Fin j → ℕ := fun i => z (Fin.castAdd k i)
  let e : Fin k → ℕ := fun i => z (Fin.natAdd j i)
  have hp : (∏ i, z i) = (∏ i, d i) * (∏ i, e i) := by
    rw [Fin.prod_univ_add]
  by_cases hd : (∏ i, d i) ≤ N
  · have he : M < ∏ i, e i := by
      apply lt_of_not_ge
      intro he'
      have hh := Nat.mul_le_mul hd he'
      rw [hp] at hz
      omega
    simp [correlationPairTest, hB e he, e]
  · have hd' : N < ∏ i, d i := lt_of_not_ge hd
    simp [correlationPairTest, hA d hd', d]

/-- Four nested divisor families can be replaced by the full N⁴ family
without changing the coefficient sum. -/
theorem four_coefficient_sum_eq_combined {j k l m N : ℕ} (n : ℕ)
    (h : Fin j → ℤ) (g : Fin k → ℤ) (i : Fin l → ℤ) (q : Fin m → ℤ)
    (A : (Fin j → ℕ) → ℝ) (B : (Fin k → ℕ) → ℝ)
    (C : (Fin l → ℕ) → ℝ) (D : (Fin m → ℕ) → ℝ)
    (hA : ∀ d, N < ∏ i, d i → A d = 0)
    (hB : ∀ d, N < ∏ i, d i → B d = 0)
    (hC : ∀ d, N < ∏ i, d i → C d = 0)
    (hD : ∀ d, N < ∏ i, d i → D d = 0) :
    (∑ z ∈ (pairedCorrelationTuples
      (pairedCorrelationTuples (boundedCorrelationTuples j N) (boundedCorrelationTuples k N))
      (pairedCorrelationTuples (boundedCorrelationTuples l N) (boundedCorrelationTuples m N))).filter
      (correlationCompatible (Fin.append (Fin.append h g) (Fin.append i q)) · n),
      divisorCoefficient (correlationPairTest (correlationPairTest A B) (correlationPairTest C D)) z) =
    ∑ z ∈ (boundedCorrelationTuples ((j+k)+(l+m)) (N^4)).filter
      (correlationCompatible (Fin.append (Fin.append h g) (Fin.append i q)) · n),
      divisorCoefficient (correlationPairTest (correlationPairTest A B) (correlationPairTest C D)) z := by
  have hAB := correlation_pair_test_product_support A B hA hB
  have hCD := correlation_pair_test_product_support C D hC hD
  calc
    _ = (∑ x ∈ (pairedCorrelationTuples (boundedCorrelationTuples j N) (boundedCorrelationTuples k N)).filter
            (correlationCompatible (Fin.append h g) · n), divisorCoefficient (correlationPairTest A B) x) *
        (∑ y ∈ (pairedCorrelationTuples (boundedCorrelationTuples l N) (boundedCorrelationTuples m N)).filter
            (correlationCompatible (Fin.append i q) · n), divisorCoefficient (correlationPairTest C D) y) :=
      paired_compatible_coefficient_sum n _ _ _ _ _ _
    _ = (∑ x ∈ (boundedCorrelationTuples (j+k) (N*N)).filter
            (correlationCompatible (Fin.append h g) · n), divisorCoefficient (correlationPairTest A B) x) *
        (∑ y ∈ (boundedCorrelationTuples (l+m) (N*N)).filter
            (correlationCompatible (Fin.append i q) · n), divisorCoefficient (correlationPairTest C D) y) := by
      rw [paired_coefficient_sum_eq_combined n h g A B hA hB,
        paired_coefficient_sum_eq_combined n i q C D hC hD]
    _ = (∑ z ∈ (pairedCorrelationTuples (boundedCorrelationTuples (j+k) (N*N))
          (boundedCorrelationTuples (l+m) (N*N))).filter
          (correlationCompatible (Fin.append (Fin.append h g) (Fin.append i q)) · n),
          divisorCoefficient (correlationPairTest (correlationPairTest A B) (correlationPairTest C D)) z) :=
      (paired_compatible_coefficient_sum n _ _ _ _ _ _).symm
    _ = _ := by
      have hh := paired_coefficient_sum_eq_combined n (Fin.append h g) (Fin.append i q)
        (correlationPairTest A B) (correlationPairTest C D) hAB hCD
      have hpow : N*N*(N*N) = N^4 := by ring
      simpa only [hpow] using hh

/-- The actual fourth moment is a sum of full combined-cutoff N⁴ divisor
correlations, ready for the uniform analytic density estimate. -/
theorem log_fourth_moment_eq_combined_correlations {N M : ℕ}
    (P : Finset ℕ) (J : Finset ℤ) (w χ : ℝ → ℝ) (L ρ : ℝ)
    (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N)
    (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (hnz : ∀ n ∈ P, ∀ a ∈ J, (n:ℤ)+a ≠ 0) :
    (∑ n ∈ P, Real.log n * (fullSimplexDivisorWeight n M w χ L J)^4) =
      ∑ S ∈ J.powerset, ∑ T ∈ J.powerset, ∑ U ∈ J.powerset, ∑ V ∈ J.powerset,
        divisorCorrelation P (boundedCorrelationTuples ((S.card+T.card)+(U.card+V.card)) (N^4))
          (Fin.append (Fin.append (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl))
            (Fin.append (U.orderEmbOfFin rfl) (V.orderEmbOfFin rfl)))
          (correlationPairTest
            (correlationPairTest (truncatedCumulativeSimplexTest M w χ L S.card)
              (truncatedCumulativeSimplexTest M w χ L T.card))
            (correlationPairTest (truncatedCumulativeSimplexTest M w χ L U.card)
              (truncatedCumulativeSimplexTest M w χ L V.card))) := by
  classical
  rw [log_fourth_moment_eq_correlations P J w χ L ρ hL hN hχ hnz]
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro T hT
  apply Finset.sum_congr rfl
  intro U hU
  apply Finset.sum_congr rfl
  intro V hV
  unfold divisorCorrelation
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
  apply four_coefficient_sum_eq_combined
  all_goals intro d hd
  all_goals exact truncatedCumulativeSimplexTest_product_cutoff M _ N w χ L ρ hL hN hχ d hd

#print axioms log_fourth_moment_eq_combined_correlations

#print axioms paired_coefficient_sum_eq_combined
#print axioms correlation_pair_test_product_support
#print axioms four_coefficient_sum_eq_combined
end PrimeShifts
