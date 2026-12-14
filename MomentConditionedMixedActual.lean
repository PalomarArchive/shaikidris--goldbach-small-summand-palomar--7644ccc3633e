module
public import MomentConditionedMixedTotal
public import MomentConditionedMixedRestriction
public import MomentMixedDimension
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The actual class-conditioned four-block marked correlation. -/
noncomputable def conditionedMarkedAllPair (M N : ℕ) (w χ G : ℝ → ℝ)
    (L Y : ℝ) (P : Finset ℕ) (b : ℕ) (a : ℤ) (p : Finset ℤ × Finset ℤ) : ℝ :=
  let W := primorial (smallRadiusCutoff L)
  divisorCorrelation (P.filter (fun n => n%W=b))
    ((boundedCorrelationTuples ((1+1)+(p.1.card+p.2.card)) (N^4)).filter
      (fun d => ∀ i, (d i).Coprime W))
    (markedPairShift p.1.card p.2.card a p) (markedPairTest M p.1.card p.2.card w χ G L) /
      (Y/(Nat.totient W:ℝ))

/-- Class-good marked shifts make restriction to coprime divisor tuples
exact for the actual four-block correlation. -/
theorem conditioned_marked_pair_eq_source (M N : ℕ) (w χ G : ℝ → ℝ)
    (L Y : ℝ) (P : Finset ℕ) (b : ℕ) (J S T : Finset ℤ) (a : ℤ)
    (ha : a ∈ J) (hS : S ⊆ J) (hT : T ⊆ J)
    (hgood : ∀ h ∈ J, shiftGoodInClass (primorial (smallRadiusCutoff L)) b h) :
    conditionedMarkedAllPair M N w χ G L Y P b a (S,T) =
      markedAllPairCorrelation M N w χ G L
        (Y/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))
        (P.filter (fun n => n % primorial (smallRadiusCutoff L) = b)) a (S,T) := by
  classical
  unfold conditionedMarkedAllPair markedAllPairCorrelation
  dsimp only
  apply congrArg (fun x : ℝ => x / (Y/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ)))
  symm
  apply conditioned_correlation_restrict_coprime
  intro i
  apply hgood
  have hi : markedPairShift S.card T.card a (S,T) i ∈
      shiftValues (markedPairShift S.card T.card a (S,T)) := by
    simp only [shiftValues, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨i,rfl⟩
  have he : shiftValues (markedPairShift S.card T.card a (S,T)) = insert a (S ∪ T) := by
    simpa only [markedPairShift,dite_true] using marked_shiftValues_eq_insert_union a S T rfl rfl
  rw [he] at hi
  rcases Finset.mem_insert.mp hi with h | h
  · simpa only [h] using ha
  · rcases Finset.mem_union.mp h with h | h
    · exact hS h
    · exact hT h

/-- The actual marker-weighted deleted square on a good source class is the
finite fixed-dimensional sum of conditioned four-block correlations. -/
theorem conditioned_marked_square_by_dimension {N M : ℕ} (P : Finset ℕ)
    (J : Finset ℤ) (a : ℤ) (target : ℕ → ℕ) (w χ G : ℝ → ℝ) (L Y ρ : ℝ) (b : ℕ)
    (ha : a ∈ J)
    (hgood : ∀ h ∈ J, shiftGoodInClass (primorial (smallRadiusCutoff L)) b h)
    (htarget : ∀ n ∈ P.filter (fun n => n % primorial (smallRadiusCutoff L) = b),
      (n:ℤ)+a = (target n:ℤ))
    (hp : ∀ n ∈ P.filter (fun n => n % primorial (smallRadiusCutoff L) = b), target n ≠ 0)
    (hGsupport : ∀ d : ℕ, N < d → G (Real.log d / L) = 0)
    (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N) (hχ : ∀ x, ρ ≤ |x| → χ x = 0) :
    (∑ n ∈ P.filter (fun n => n % primorial (smallRadiusCutoff L) = b),
      Real.log n * ((fullPrimeMarker (target n) L G)^2 *
        (simplexDeletedWeight N n M w χ L J a)^2)) /
          (Y/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) =
      ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
        ∑ S ∈ (J.erase a).powerset.filter (fun S => S.card = j),
          ∑ T ∈ (J.erase a).powerset.filter (fun T => T.card = k),
            conditionedMarkedAllPair M N w χ G L Y P b a (S,T) := by
  rw [marked_deleted_square_by_dimension (P.filter (fun n => n % primorial (smallRadiusCutoff L) = b))
    J a target w χ G L (Y/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) ρ
    htarget hp hGsupport hL hN hχ]
  apply Finset.sum_congr rfl; intro j hj
  apply Finset.sum_congr rfl; intro k hk
  apply Finset.sum_congr rfl; intro S hS
  apply Finset.sum_congr rfl; intro T hT
  have hSj : S ⊆ J := (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1).trans (Finset.erase_subset _ _)
  have hTj : T ⊆ J := (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1).trans (Finset.erase_subset _ _)
  exact (conditioned_marked_pair_eq_source M N w χ G L Y P b J S T a ha hSj hTj hgood).symm

/-- A fixed-dimensional family of actual conditioned correlations is
exactly the generic off-diagonal sum used in the convergence theorem. -/
theorem conditioned_marked_offsum_eq_actual (M N j k : ℕ) (w χ G : ℝ → ℝ)
    (L Y : ℝ) (P : Finset ℕ) (b : ℕ) (a : ℤ)
    (Q : Finset (Finset ℤ × Finset ℤ))
    (hdim : ∀ p ∈ Q, p.1.card = j ∧ p.2.card = k) :
    conditionedMarkedOffSum M j k w χ G Q a (N^4) P Y L b =
      ∑ p ∈ Q, conditionedMarkedAllPair M N w χ G L Y P b a p := by
  classical
  unfold conditionedMarkedOffSum
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hs,ht⟩ := hdim p hp
  dsimp only [conditionedMarkedAllPair]
  rw [hs, ht]

#print axioms conditioned_marked_offsum_eq_actual
#print axioms conditioned_marked_pair_eq_source
#print axioms conditioned_marked_square_by_dimension
end PrimeShifts
