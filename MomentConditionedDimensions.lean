module
public import MomentConditionedRestriction
public import MomentConditionedPointBound
public import MomentDimensionPartition
@[expose] public section
namespace PrimeShifts
open Finset

/-- On a good class, the primorial-restricted fixed-dimensional correlation
equals the corresponding correlation on the filtered source set. -/
theorem conditioned_fixed_eq_source_class (M j k : ℕ) (w χ : ℝ → ℝ)
    (L : ℝ) (N : ℕ) (P : Finset ℕ) (Y : ℝ) (b : ℕ)
    (J S T : Finset ℤ) (hS : S ⊆ J) (hT : T ⊆ J)
    (hgood : ∀ a ∈ J, shiftGoodInClass (primorial (smallRadiusCutoff L)) b a) :
    conditionedFixedCorrelation M j k w χ L N P Y b S T =
      fixedDimensionCorrelation M j k w χ L N
        (P.filter (fun p => p % primorial (smallRadiusCutoff L) = b))
        (Y / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) (S,T) := by
  classical
  by_cases hs : S.card = j
  · by_cases ht : T.card = k
    · simp only [conditionedFixedCorrelation, fixedDimensionCorrelation, dite_eq_left hs, dite_eq_left ht]
      apply congrArg (fun x : ℝ => x / (Y / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)))
      symm
      apply conditioned_correlation_restrict_coprime
      intro i
      have hi : (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i ∈
          shiftValues (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) := by
        simp only [shiftValues, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨i,rfl⟩
      rw [paired_shiftValues_eq_union S T hs ht] at hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact hgood _ (hS hi)
      · exact hgood _ (hT hi)
    · simp [conditionedFixedCorrelation, fixedDimensionCorrelation, hs, ht]
  · simp [conditionedFixedCorrelation, fixedDimensionCorrelation, hs]

/-- The actual normalized second moment on a good class partitions into the
fixed-dimensional primorial-coprime correlation blocks. -/
theorem conditioned_second_moment_by_dimension {N M : ℕ}
    (P : Finset ℕ) (J : Finset ℤ) (w χ : ℝ → ℝ) (L ρ Y : ℝ) (b : ℕ)
    (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N)
    (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (hgood : ∀ a ∈ J, shiftGoodInClass (primorial (smallRadiusCutoff L)) b a)
    (hnz : ∀ n ∈ P.filter (fun n => n % primorial (smallRadiusCutoff L) = b),
      ∀ a ∈ J, (n:ℤ)+a ≠ 0) :
    (∑ n ∈ P.filter (fun n => n % primorial (smallRadiusCutoff L) = b),
      Real.log n * (fullSimplexDivisorWeight n M w χ L J)^2) /
        (Y / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) =
      ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
        ∑ S ∈ J.powerset.filter (fun S => S.card = j),
          ∑ T ∈ J.powerset.filter (fun T => T.card = k),
            conditionedFixedCorrelation M j k w χ L (N*N) P Y b S T := by
  classical
  rw [normalized_second_moment_by_dimension
    (P.filter (fun n => n % primorial (smallRadiusCutoff L) = b)) J w χ L ρ
      (Y / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) hL hN hχ hnz]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro T hT
  symm
  exact conditioned_fixed_eq_source_class M j k w χ L (N*N) P Y b J S T
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) hgood

/-- A square sum splits exactly into unequal pairs and the diagonal. -/
theorem subset_square_sum_split (A : Finset (Finset ℤ))
    (f : Finset ℤ → Finset ℤ → ℝ) :
    (∑ S ∈ A, ∑ T ∈ A, f S T) =
      (∑ p ∈ (A.product A).filter (fun p => p.1 ≠ p.2), f p.1 p.2) +
      ∑ S ∈ A, f S S := by
  classical
  let Q := A.product A
  have hdiag : (∑ p ∈ Q.filter (fun p => ¬ p.1 ≠ p.2), f p.1 p.2) =
      ∑ S ∈ A, f S S := by
    dsimp [Q]
    rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro S hS
    simp [hS]
  have hsplit := Finset.sum_filter_add_sum_filter_not Q
    (fun p : Finset ℤ × Finset ℤ => p.1 ≠ p.2) (fun p => f p.1 p.2)
  rw [hdiag] at hsplit
  simpa [Q, Finset.product_eq_sprod, Finset.sum_product] using hsplit.symm

#print axioms conditioned_second_moment_by_dimension
#print axioms subset_square_sum_split
end PrimeShifts
