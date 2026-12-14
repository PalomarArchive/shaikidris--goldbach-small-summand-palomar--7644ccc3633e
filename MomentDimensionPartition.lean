module
public import MomentSecondCombined
public import MomentActualErrorSum
@[expose] public section
namespace PrimeShifts
open Finset

/-- A sum over a finite family of subsets can be grouped by cardinality. -/
theorem subset_sum_by_dimension (A : Finset (Finset ℤ)) (K : ℕ)
    (hK : ∀ S ∈ A, S.card ≤ K) (f : Finset ℤ → ℝ) :
    (∑ S ∈ A, f S) =
      ∑ j ∈ Finset.range (K+1), ∑ S ∈ A.filter (fun S => S.card = j), f S := by
  classical
  have hmap : ∀ S ∈ A, S.card ∈ Finset.range (K+1) := by
    intro S hS
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hK S hS))
  exact (Finset.sum_fiberwise_of_maps_to hmap f).symm

/-- Both subset coordinates can be grouped by size, so only fixed-dimension
correlation estimates are needed when subset size is bounded. -/
theorem subset_pair_sum_by_dimension (A : Finset (Finset ℤ)) (K : ℕ)
    (hK : ∀ S ∈ A, S.card ≤ K) (f : Finset ℤ → Finset ℤ → ℝ) :
    (∑ S ∈ A, ∑ T ∈ A, f S T) =
      ∑ j ∈ Finset.range (K+1), ∑ k ∈ Finset.range (K+1),
        ∑ S ∈ A.filter (fun S => S.card = j),
          ∑ T ∈ A.filter (fun T => T.card = k), f S T := by
  classical
  rw [subset_sum_by_dimension A K hK]
  apply Finset.sum_congr rfl
  intro j hj
  conv_lhs => enter [2, S]; rw [subset_sum_by_dimension A K hK]
  rw [Finset.sum_comm]

/-- The size-truncated test vanishes identically beyond its cutoff. -/
theorem truncated_simplex_test_above_cutoff (M j : ℕ) (w χ : ℝ → ℝ)
    (L : ℝ) (d : Fin j → ℕ) (h : M < j) :
    truncatedCumulativeSimplexTest M w χ L j d = 0 := by
  simp [truncatedCumulativeSimplexTest, Nat.not_le_of_gt h]

/-- A paired correlation is zero when either dimension exceeds the cutoff. -/
theorem fixed_dimension_correlation_above_cutoff (M j k : ℕ) (w χ : ℝ → ℝ)
    (L : ℝ) (N : ℕ) (P : Finset ℕ) (Y : ℝ) (S T : Finset ℤ)
    (h : M < j ∨ M < k) :
    fixedDimensionCorrelation M j k w χ L N P Y (S,T) = 0 := by
  classical
  by_cases hs : S.card = j
  · by_cases ht : T.card = k
    · rcases h with hj | hk
      · simp [fixedDimensionCorrelation, hs, ht, divisorCorrelation,
          divisorCoefficient, truncatedCumulativeSimplexTest, Nat.not_le_of_gt hj]
      · simp [fixedDimensionCorrelation, hs, ht, divisorCorrelation,
          divisorCoefficient, truncatedCumulativeSimplexTest, Nat.not_le_of_gt hk]
    · simp [fixedDimensionCorrelation, hs, ht]
  · simp [fixedDimensionCorrelation, hs]

/-- The normalized concrete second moment is exactly the finite double sum
of fixed-dimension correlations up to the manuscript's cutoff. -/
theorem normalized_second_moment_by_dimension {N M : ℕ}
    (P : Finset ℕ) (J : Finset ℤ) (w χ : ℝ → ℝ) (L ρ Y : ℝ)
    (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N)
    (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (hnz : ∀ n ∈ P, ∀ a ∈ J, (n:ℤ)+a ≠ 0) :
    (∑ n ∈ P, Real.log n * (fullSimplexDivisorWeight n M w χ L J)^2) / Y =
      ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
        ∑ S ∈ J.powerset.filter (fun S => S.card = j),
          ∑ T ∈ J.powerset.filter (fun T => T.card = k),
            fixedDimensionCorrelation M j k w χ L (N*N) P Y (S,T) := by
  classical
  rw [log_second_moment_eq_combined_correlations P J w χ L ρ hL hN hχ hnz]
  simp_rw [Finset.sum_div]
  let f : Finset ℤ → Finset ℤ → ℝ := fun S T =>
    fixedDimensionCorrelation M S.card T.card w χ L (N*N) P Y (S,T)
  have hraw : (∑ S ∈ J.powerset, ∑ T ∈ J.powerset,
      divisorCorrelation P (boundedCorrelationTuples (S.card+T.card) (N*N))
        (Fin.append (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl))
        (fun z => truncatedCumulativeSimplexTest M w χ L S.card
          (fun i => z (Fin.castAdd T.card i)) *
          truncatedCumulativeSimplexTest M w χ L T.card
          (fun i => z (Fin.natAdd S.card i))) / Y) =
      ∑ S ∈ J.powerset, ∑ T ∈ J.powerset, f S T := by
    simp [f, fixedDimensionCorrelation]
  rw [hraw]
  let A := J.powerset.filter (fun S => S.card ≤ M)
  have hA : A ⊆ J.powerset := Finset.filter_subset _ _
  have hcard : ∀ S ∈ A, S.card ≤ M := fun S hS => (Finset.mem_filter.mp hS).2
  have hrestrict : (∑ S ∈ A, ∑ T ∈ A, f S T) =
      ∑ S ∈ J.powerset, ∑ T ∈ J.powerset, f S T := by
    calc
      _ = ∑ S ∈ A, ∑ T ∈ J.powerset, f S T := by
        apply Finset.sum_congr rfl
        intro S hS
        apply Finset.sum_subset hA
        intro T hT hnot
        have ht : M < T.card := by
          have : ¬ T.card ≤ M := by
            intro hh
            exact hnot (Finset.mem_filter.mpr ⟨hT,hh⟩)
          omega
        exact fixed_dimension_correlation_above_cutoff M S.card T.card w χ L (N*N) P Y S T (Or.inr ht)
      _ = _ := by
        apply Finset.sum_subset hA
        intro S hS hnot
        have hs : M < S.card := by
          have : ¬ S.card ≤ M := by
            intro hh
            exact hnot (Finset.mem_filter.mpr ⟨hS,hh⟩)
          omega
        apply Finset.sum_eq_zero
        intro T hT
        exact fixed_dimension_correlation_above_cutoff M S.card T.card w χ L (N*N) P Y S T (Or.inl hs)
  rw [← hrestrict, subset_pair_sum_by_dimension A M hcard f]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  have hjM : j ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hkM : k ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hjfilter : A.filter (fun S => S.card = j) = J.powerset.filter (fun S => S.card = j) := by
    ext S
    simp only [A, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hS,_⟩,heq⟩
      exact ⟨hS,heq⟩
    · rintro ⟨hS,heq⟩
      exact ⟨⟨hS,by omega⟩,heq⟩
  have hkfilter : A.filter (fun S => S.card = k) = J.powerset.filter (fun S => S.card = k) := by
    ext S
    simp only [A, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hS,_⟩,heq⟩
      exact ⟨hS,heq⟩
    · rintro ⟨hS,heq⟩
      exact ⟨⟨hS,by omega⟩,heq⟩
  rw [hjfilter,hkfilter]
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro T hT
  have hs := (Finset.mem_filter.mp hS).2
  have ht := (Finset.mem_filter.mp hT).2
  subst j
  subst k
  rfl

#print axioms subset_pair_sum_by_dimension
#print axioms truncated_simplex_test_above_cutoff
#print axioms fixed_dimension_correlation_above_cutoff
#print axioms normalized_second_moment_by_dimension
end PrimeShifts
