module
public import MomentUnionCounts
@[expose] public section
namespace PrimeShifts
open Finset

/-- The total union-scale weight is bounded by a finite geometric sum. -/
theorem subsetPairs_union_scale_sum {α : Type*} [DecidableEq α]
    (J : Finset α) (L : ℝ) (hL : 0 < L) :
    (∑ p ∈ J.powerset.product J.powerset, L^(-((p.1 ∪ p.2).card : ℤ))) ≤
      ∑ t ∈ Finset.range (J.card+1), ((4 * J.card : ℝ) / L)^t := by
  classical
  have hmap : ∀ p ∈ J.powerset.product J.powerset,
      (p.1 ∪ p.2).card ∈ Finset.range (J.card+1) := by
    intro p hp
    have hp := Finset.mem_product.mp hp
    have hs := Finset.mem_powerset.mp hp.1
    have ht := Finset.mem_powerset.mp hp.2
    have hsub : p.1 ∪ p.2 ⊆ J := Finset.union_subset hs ht
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card hsub))
  have heq := Finset.sum_fiberwise_of_maps_to hmap
    (fun p : Finset α × Finset α => L^(-((p.1 ∪ p.2).card : ℤ)))
  rw [← heq]
  apply Finset.sum_le_sum
  intro t ht
  change (∑ p ∈ subsetPairsUnionSize J t, L^(-((p.1 ∪ p.2).card : ℤ))) ≤ _
  have hsum : (∑ p ∈ subsetPairsUnionSize J t, L^(-((p.1 ∪ p.2).card : ℤ))) =
      ((subsetPairsUnionSize J t).card : ℝ) * L^(-(t : ℤ)) := by
    calc
      _ = ∑ _p ∈ subsetPairsUnionSize J t, L^(-(t : ℤ)) := by
        apply Finset.sum_congr rfl
        intro p hp
        have hcard := (Finset.mem_filter.mp hp).2
        rw [hcard]
      _ = _ := by simp
  rw [hsum]
  calc
    _ ≤ (((4 * J.card)^t : ℕ) : ℝ) * L^(-(t : ℤ)) := by
      apply mul_le_mul_of_nonneg_right _ (zpow_nonneg hL.le _)
      exact_mod_cast subsetPairsUnionSize_card_le_pow J t
    _ = _ := by
      simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, zpow_neg, zpow_natCast, div_eq_mul_inv]
      ring

/-- The progression contribution and the union-scaled analytic contribution
are summed separately over any selected subset pairs. -/
theorem subsetPairs_total_error_bound {α : Type*} [DecidableEq α]
    (J : Finset α) (Q : Finset (Finset α × Finset α))
    (hQ : Q ⊆ J.powerset.product J.powerset)
    (L A R : ℝ) (hL : 0 < L) (hR : 0 ≤ R)
    (e : Finset α × Finset α → ℝ)
    (hpoint : ∀ p ∈ Q, |e p| ≤ A + R * L^(-((p.1 ∪ p.2).card : ℤ))) :
    |∑ p ∈ Q, e p| ≤ (Q.card : ℝ) * A +
      R * ∑ t ∈ Finset.range (J.card+1), ((4 * J.card : ℝ) / L)^t := by
  have hscale : (∑ p ∈ Q, L^(-((p.1 ∪ p.2).card : ℤ))) ≤
      ∑ t ∈ Finset.range (J.card+1), ((4 * J.card : ℝ) / L)^t := by
    calc
      _ ≤ ∑ p ∈ J.powerset.product J.powerset, L^(-((p.1 ∪ p.2).card : ℤ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hQ (by intros; exact zpow_nonneg hL.le _)
      _ ≤ _ := subsetPairs_union_scale_sum J L hL
  calc
    _ ≤ ∑ p ∈ Q, |e p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ Q, (A + R * L^(-((p.1 ∪ p.2).card : ℤ))) := by
      apply Finset.sum_le_sum
      exact hpoint
    _ = (Q.card : ℝ) * A + R * ∑ p ∈ Q, L^(-((p.1 ∪ p.2).card : ℤ)) := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by gcongr

#print axioms subsetPairs_total_error_bound

#print axioms subsetPairs_union_scale_sum
end PrimeShifts
