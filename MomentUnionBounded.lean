module
public import MomentUnionSummation
@[expose] public section
namespace PrimeShifts
open Finset

/-- A selected family whose unions have size at most K needs only K+1 terms
in the union-scale geometric bound. -/
theorem subsetPairs_union_scale_sum_bounded {α : Type*} [DecidableEq α]
    (J : Finset α) (Q : Finset (Finset α × Finset α)) (K : ℕ)
    (hQ : Q ⊆ J.powerset.product J.powerset)
    (hK : ∀ p ∈ Q, (p.1 ∪ p.2).card ≤ K) (L : ℝ) (hL : 0 < L) :
    (∑ p ∈ Q, L^(-((p.1 ∪ p.2).card : ℤ))) ≤
      ∑ t ∈ Finset.range (K+1), ((4 * J.card : ℝ) / L)^t := by
  classical
  have hmap : ∀ p ∈ Q, (p.1 ∪ p.2).card ∈ Finset.range (K+1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hK p hp))
  have heq := Finset.sum_fiberwise_of_maps_to hmap
    (fun p : Finset α × Finset α => L^(-((p.1 ∪ p.2).card : ℤ)))
  rw [← heq]
  apply Finset.sum_le_sum
  intro t ht
  have hfiber : Q.filter (fun p => (p.1 ∪ p.2).card = t) ⊆ subsetPairsUnionSize J t := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hQ hp'.1, hp'.2⟩
  have hsum : (∑ p ∈ Q.filter (fun p => (p.1 ∪ p.2).card = t),
      L^(-((p.1 ∪ p.2).card : ℤ))) =
      ((Q.filter (fun p => (p.1 ∪ p.2).card = t)).card : ℝ) * L^(-(t : ℤ)) := by
    calc
      _ = ∑ _p ∈ Q.filter (fun p => (p.1 ∪ p.2).card = t), L^(-(t : ℤ)) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [(Finset.mem_filter.mp hp).2]
      _ = _ := by simp
  rw [hsum]
  calc
    _ ≤ ((subsetPairsUnionSize J t).card : ℝ) * L^(-(t : ℤ)) := by
      apply mul_le_mul_of_nonneg_right _ (zpow_nonneg hL.le _)
      exact_mod_cast Finset.card_le_card hfiber
    _ ≤ (((4 * J.card)^t : ℕ) : ℝ) * L^(-(t : ℤ)) := by
      apply mul_le_mul_of_nonneg_right _ (zpow_nonneg hL.le _)
      exact_mod_cast subsetPairsUnionSize_card_le_pow J t
    _ = _ := by
      simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, zpow_neg, zpow_natCast, div_eq_mul_inv]
      ring

/-- Aggregate errors with a fixed maximum union size. -/
theorem subsetPairs_total_error_bound_bounded {α : Type*} [DecidableEq α]
    (J : Finset α) (Q : Finset (Finset α × Finset α)) (K : ℕ)
    (hQ : Q ⊆ J.powerset.product J.powerset)
    (hK : ∀ p ∈ Q, (p.1 ∪ p.2).card ≤ K)
    (L A R : ℝ) (hL : 0 < L) (hR : 0 ≤ R)
    (e : Finset α × Finset α → ℝ)
    (hpoint : ∀ p ∈ Q, |e p| ≤ A + R * L^(-((p.1 ∪ p.2).card : ℤ))) :
    |∑ p ∈ Q, e p| ≤ (Q.card : ℝ) * A +
      R * ∑ t ∈ Finset.range (K+1), ((4 * J.card : ℝ) / L)^t := by
  have hscale := subsetPairs_union_scale_sum_bounded J Q K hQ hK L hL
  calc
    _ ≤ ∑ p ∈ Q, |e p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ Q, (A + R * L^(-((p.1 ∪ p.2).card : ℤ))) := by
      apply Finset.sum_le_sum
      exact hpoint
    _ = (Q.card : ℝ) * A + R * ∑ p ∈ Q, L^(-((p.1 ∪ p.2).card : ℤ)) := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by gcongr

/-- Selecting subsets of sizes j and k gives at most |J|^(j+k) pairs. -/
theorem subsetPairs_fixed_dimensions_card_le {α : Type*} [DecidableEq α]
    (J : Finset α) (Q : Finset (Finset α × Finset α)) (j k : ℕ)
    (hQ : Q ⊆ J.powerset.product J.powerset)
    (hdim : ∀ p ∈ Q, p.1.card = j ∧ p.2.card = k) :
    Q.card ≤ J.card^(j+k) := by
  classical
  have hsub : Q ⊆ (J.powersetCard j).product (J.powersetCard k) := by
    intro p hp
    have ⟨hs,ht⟩ := Finset.mem_product.mp (hQ hp)
    have ⟨hjs,hkt⟩ := hdim p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hs,hjs⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp ht,hkt⟩⟩
  calc
    _ ≤ ((J.powersetCard j).product (J.powersetCard k)).card := Finset.card_le_card hsub
    _ = J.card.choose j * J.card.choose k := by simp [Finset.card_product, Finset.card_powersetCard]
    _ ≤ J.card^j * J.card^k := Nat.mul_le_mul (Nat.choose_le_pow J.card j) (Nat.choose_le_pow J.card k)
    _ = J.card^(j+k) := by rw [pow_add]

#print axioms subsetPairs_fixed_dimensions_card_le

#print axioms subsetPairs_total_error_bound_bounded
#print axioms subsetPairs_union_scale_sum_bounded
end PrimeShifts
