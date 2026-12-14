module
public import MomentUnionScale
public import Mathlib.Data.Nat.Choose.Bounds
@[expose] public section
namespace PrimeShifts
open Finset

/-- Pairs of subsets with a fixed union size. -/
noncomputable def subsetPairsUnionSize {α : Type*} [DecidableEq α]
    (J : Finset α) (t : ℕ) : Finset (Finset α × Finset α) :=
  (J.powerset.product J.powerset).filter (fun p => (p.1 ∪ p.2).card = t)

/-- Each union of size t supports at most 4^t ordered pairs of subsets. -/
theorem subsetPairsUnionSize_card_le {α : Type*} [DecidableEq α]
    (J : Finset α) (t : ℕ) :
    (subsetPairsUnionSize J t).card ≤ (J.powersetCard t).card * 4^t := by
  classical
  let B := (J.powersetCard t).biUnion (fun U => U.powerset.product U.powerset)
  have hsub : subsetPairsUnionSize J t ⊆ B := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hpJ := Finset.mem_product.mp hp'.1
    have hS := Finset.mem_powerset.mp hpJ.1
    have hT := Finset.mem_powerset.mp hpJ.2
    apply Finset.mem_biUnion.mpr
    refine ⟨p.1 ∪ p.2, ?_, ?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.union_subset hS hT, hp'.2⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.subset_union_left,
        Finset.mem_powerset.mpr Finset.subset_union_right⟩
  calc
    _ ≤ B.card := Finset.card_le_card hsub
    _ ≤ ∑ U ∈ J.powersetCard t, (U.powerset.product U.powerset).card := Finset.card_biUnion_le
    _ = ∑ _U ∈ J.powersetCard t, 4^t := by
      apply Finset.sum_congr rfl
      intro U hU
      have hc := (Finset.mem_powersetCard.mp hU).2
      simp [Finset.card_product, Finset.card_powerset, hc, ← mul_pow]
    _ = (J.powersetCard t).card * 4^t := by simp

/-- At a fixed union size t, there are at most (4|J|)^t pairs. -/
theorem subsetPairsUnionSize_card_le_pow {α : Type*} [DecidableEq α]
    (J : Finset α) (t : ℕ) :
    (subsetPairsUnionSize J t).card ≤ (4 * J.card)^t := by
  calc
    _ ≤ (J.powersetCard t).card * 4^t := subsetPairsUnionSize_card_le J t
    _ ≤ J.card^t * 4^t := Nat.mul_le_mul_right _ (by simpa [Finset.card_powersetCard] using Nat.choose_le_pow J.card t)
    _ = (4 * J.card)^t := by rw [mul_pow, mul_comm]

/-- Uniform errors of size R/L^t aggregate at fixed union size t with
cost at most R(4|J|/L)^t. -/
theorem subsetPairs_fixed_union_error_bound {α : Type*} [DecidableEq α]
    (J : Finset α) (t : ℕ) (L R : ℝ) (hL : 0 < L) (hR : 0 ≤ R)
    (e : Finset α × Finset α → ℝ)
    (hpoint : ∀ p ∈ subsetPairsUnionSize J t, |e p| ≤ R * L^(-(t : ℤ))) :
    |∑ p ∈ subsetPairsUnionSize J t, e p| ≤ R * ((4 * J.card : ℝ) / L)^t := by
  have hn : 0 ≤ R * L^(-(t : ℤ)) := mul_nonneg hR (zpow_nonneg hL.le _)
  calc
    _ ≤ ∑ p ∈ subsetPairsUnionSize J t, |e p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ subsetPairsUnionSize J t, R * L^(-(t : ℤ)) := by
      apply Finset.sum_le_sum
      exact hpoint
    _ = ((subsetPairsUnionSize J t).card : ℝ) * (R * L^(-(t : ℤ))) := by simp
    _ ≤ (((4 * J.card)^t : ℕ) : ℝ) * (R * L^(-(t : ℤ))) := by
      apply mul_le_mul_of_nonneg_right _ hn
      exact_mod_cast subsetPairsUnionSize_card_le_pow J t
    _ = R * ((4 * J.card : ℝ) / L)^t := by
      simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, zpow_neg, zpow_natCast, div_pow, div_eq_mul_inv]
      ring

#print axioms subsetPairs_fixed_union_error_bound

#print axioms subsetPairsUnionSize_card_le_pow

#print axioms subsetPairsUnionSize_card_le
end PrimeShifts
