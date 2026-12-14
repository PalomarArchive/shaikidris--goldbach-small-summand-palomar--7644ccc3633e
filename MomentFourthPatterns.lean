module
public import SmallRadiusMomentConstructed
@[expose] public section
namespace PrimeShifts
open Finset

/-- Exact expansion of the weighted fourth moment into four subset sums. -/
theorem finite_weighted_fourth_expansion {α β : Type*} (P : Finset α) (Q : Finset β)
    (w : α → ℝ) (f : α → β → ℝ) :
    (∑ n ∈ P, w n * (∑ S ∈ Q, f n S)^4) =
      ∑ S ∈ Q, ∑ T ∈ Q, ∑ U ∈ Q, ∑ V ∈ Q,
        ∑ n ∈ P, w n * (f n S * f n T * f n U * f n V) := by
  classical
  calc
    _ = ∑ n ∈ P, ∑ S ∈ Q, ∑ T ∈ Q, ∑ U ∈ Q, ∑ V ∈ Q,
        w n * (f n S * f n T * f n U * f n V) := by
      apply Finset.sum_congr rfl
      intro n hn
      simp only [pow_succ, pow_zero, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro d hd
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S hS
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro T hT
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro U hU
      rw [Finset.sum_comm]

/-- The actual divisor weight has the exact four-subset expansion used by
the fourth-moment argument. -/
theorem log_fourth_moment_subset_expansion {N M : ℕ}
    (P : Finset ℕ) (J : Finset ℤ) (w χ : ℝ → ℝ) (L ρ : ℝ)
    (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N)
    (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (hnz : ∀ n ∈ P, ∀ a ∈ J, (n:ℤ)+a ≠ 0) :
    (∑ n ∈ P, Real.log n * (fullSimplexDivisorWeight n M w χ L J)^4) =
      ∑ S ∈ J.powerset, ∑ T ∈ J.powerset, ∑ U ∈ J.powerset, ∑ V ∈ J.powerset,
        ∑ n ∈ P, Real.log n *
          (canonicalConcreteWeight N n (truncatedCumulativeSimplexTest M w χ L) S *
           canonicalConcreteWeight N n (truncatedCumulativeSimplexTest M w χ L) T *
           canonicalConcreteWeight N n (truncatedCumulativeSimplexTest M w χ L) U *
           canonicalConcreteWeight N n (truncatedCumulativeSimplexTest M w χ L) V) := by
  classical
  have hbridge (n : ℕ) (hn : n ∈ P) :
      simplexFullWeight N n M w χ L J = fullSimplexDivisorWeight n M w χ L J :=
    simplexFullWeight_eq_fullDivisorWeight w χ L ρ J hL hN hχ (hnz n hn)
  calc
    _ = ∑ n ∈ P, Real.log n * (simplexFullWeight N n M w χ L J)^4 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [hbridge n hn]
    _ = _ := finite_weighted_fourth_expansion P J.powerset (fun n => Real.log n)
      (fun n S => canonicalConcreteWeight N n (truncatedCumulativeSimplexTest M w χ L) S)

#print axioms log_fourth_moment_subset_expansion

noncomputable def fourSubsetUnion {α : Type*} [DecidableEq α]
    (p : (Finset α × Finset α) × (Finset α × Finset α)) : Finset α :=
  (p.1.1 ∪ p.1.2) ∪ (p.2.1 ∪ p.2.2)

noncomputable def fourSubsetPatterns {α : Type*} [DecidableEq α] (J U : Finset α) :
    Finset ((Finset α × Finset α) × (Finset α × Finset α)) :=
  ((J.powerset.product J.powerset).product (J.powerset.product J.powerset)).filter
    (fun p => fourSubsetUnion p = U)

/-- For a fixed union U, there are at most 16^|U| ordered four-subset
patterns; the bound is independent of the ambient shift set J. -/
theorem four_subset_patterns_card_le {α : Type*} [DecidableEq α] (J U : Finset α) :
    (fourSubsetPatterns J U).card ≤ 16^U.card := by
  classical
  let R := (U.powerset.product U.powerset).product (U.powerset.product U.powerset)
  have hsub : fourSubsetPatterns J U ⊆ R := by
    intro p hp
    have hu := (Finset.mem_filter.mp hp).2
    have h1 : p.1.1 ⊆ U := by rw [← hu]; exact Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
    have h2 : p.1.2 ⊆ U := by rw [← hu]; exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
    have h3 : p.2.1 ⊆ U := by rw [← hu]; exact Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right
    have h4 : p.2.2 ⊆ U := by rw [← hu]; exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr h1,Finset.mem_powerset.mpr h2⟩,
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr h3,Finset.mem_powerset.mpr h4⟩⟩
  calc
    _ ≤ R.card := Finset.card_le_card hsub
    _ = 16^U.card := by
      change ((U.powerset.product U.powerset).product (U.powerset.product U.powerset)).card = 16^U.card
      simp only [Finset.product_eq_sprod, Finset.card_product, Finset.card_powerset]
      rw [← Nat.mul_pow, ← Nat.mul_pow]

/-- Ordered quadruples of subsets grouped by the size of their union. -/
noncomputable def fourSubsetUnionSize {α : Type*} [DecidableEq α]
    (J : Finset α) (t : ℕ) : Finset ((Finset α × Finset α) × (Finset α × Finset α)) :=
  ((J.powerset.product J.powerset).product (J.powerset.product J.powerset)).filter
    (fun p => (fourSubsetUnion p).card = t)

/-- At each union size t, the actual four-subset expansion has at most
(16 |J|)^t terms. -/
theorem four_subset_union_size_card_le {α : Type*} [DecidableEq α]
    (J : Finset α) (t : ℕ) :
    (fourSubsetUnionSize J t).card ≤ (16*J.card)^t := by
  classical
  let B := (J.powersetCard t).biUnion (fun U => fourSubsetPatterns J U)
  have hsub : fourSubsetUnionSize J t ⊆ B := by
    intro p hp
    have ⟨hpJ,ht⟩ := Finset.mem_filter.mp hp
    have ⟨hl,hr⟩ := Finset.mem_product.mp hpJ
    have ⟨ha,hb⟩ := Finset.mem_product.mp hl
    have ⟨hc,hd⟩ := Finset.mem_product.mp hr
    have hU : fourSubsetUnion p ⊆ J := by
      exact Finset.union_subset (Finset.union_subset (Finset.mem_powerset.mp ha) (Finset.mem_powerset.mp hb))
        (Finset.union_subset (Finset.mem_powerset.mp hc) (Finset.mem_powerset.mp hd))
    apply Finset.mem_biUnion.mpr
    exact ⟨fourSubsetUnion p, Finset.mem_powersetCard.mpr ⟨hU,ht⟩,
      Finset.mem_filter.mpr ⟨hpJ,rfl⟩⟩
  calc
    _ ≤ B.card := Finset.card_le_card hsub
    _ ≤ ∑ U ∈ J.powersetCard t, (fourSubsetPatterns J U).card := Finset.card_biUnion_le
    _ ≤ ∑ _U ∈ J.powersetCard t, 16^t := by
      apply Finset.sum_le_sum
      intro U hU
      simpa only [(Finset.mem_powersetCard.mp hU).2] using four_subset_patterns_card_le J U
    _ = (J.powersetCard t).card * 16^t := by simp
    _ ≤ J.card^t * 16^t := Nat.mul_le_mul_right _ (by simpa [Finset.card_powersetCard] using Nat.choose_le_pow J.card t)
    _ = (16*J.card)^t := by rw [mul_pow, mul_comm]

/-- Union-scaled errors across the fourth-moment expansion aggregate with
one geometric term per possible union size. -/
theorem four_subset_union_scale_sum_bounded {α : Type*} [DecidableEq α]
    (J : Finset α) (Q : Finset ((Finset α × Finset α) × (Finset α × Finset α))) (K : ℕ)
    (hQ : Q ⊆ (J.powerset.product J.powerset).product (J.powerset.product J.powerset))
    (hK : ∀ p ∈ Q, (fourSubsetUnion p).card ≤ K) (L : ℝ) (hL : 0 < L) :
    (∑ p ∈ Q, L^(-((fourSubsetUnion p).card : ℤ))) ≤
      ∑ t ∈ Finset.range (K+1), ((16 * J.card : ℝ) / L)^t := by
  classical
  have hmap : ∀ p ∈ Q, (fourSubsetUnion p).card ∈ Finset.range (K+1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hK p hp))
  have heq := Finset.sum_fiberwise_of_maps_to hmap
    (fun p : (Finset α × Finset α) × (Finset α × Finset α) => L^(-((fourSubsetUnion p).card : ℤ)))
  rw [← heq]
  apply Finset.sum_le_sum
  intro t ht
  have hfiber : Q.filter (fun p => (fourSubsetUnion p).card = t) ⊆ fourSubsetUnionSize J t := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hQ hp'.1,hp'.2⟩
  have hsum : (∑ p ∈ Q.filter (fun p => (fourSubsetUnion p).card = t),
      L^(-((fourSubsetUnion p).card : ℤ))) =
      ((Q.filter (fun p => (fourSubsetUnion p).card = t)).card : ℝ) * L^(-(t : ℤ)) := by
    calc
      _ = ∑ _p ∈ Q.filter (fun p => (fourSubsetUnion p).card = t), L^(-(t : ℤ)) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [(Finset.mem_filter.mp hp).2]
      _ = _ := by simp
  rw [hsum]
  calc
    _ ≤ ((fourSubsetUnionSize J t).card : ℝ) * L^(-(t : ℤ)) := by
      apply mul_le_mul_of_nonneg_right _ (zpow_nonneg hL.le _)
      exact_mod_cast Finset.card_le_card hfiber
    _ ≤ (((16 * J.card)^t : ℕ) : ℝ) * L^(-(t : ℤ)) := by
      apply mul_le_mul_of_nonneg_right _ (zpow_nonneg hL.le _)
      exact_mod_cast four_subset_union_size_card_le J t
    _ = _ := by
      simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, zpow_neg, zpow_natCast, div_eq_mul_inv]
      ring

/-- Uniform fourth-moment correlation errors sum to an explicit
union-size geometric bound. -/
theorem four_subset_total_error_bound {α : Type*} [DecidableEq α]
    (J : Finset α) (Q : Finset ((Finset α × Finset α) × (Finset α × Finset α))) (K : ℕ)
    (hQ : Q ⊆ (J.powerset.product J.powerset).product (J.powerset.product J.powerset))
    (hK : ∀ p ∈ Q, (fourSubsetUnion p).card ≤ K)
    (L A R : ℝ) (hL : 0 < L) (hR : 0 ≤ R)
    (e : (Finset α × Finset α) × (Finset α × Finset α) → ℝ)
    (hpoint : ∀ p ∈ Q, |e p| ≤ A + R * L^(-((fourSubsetUnion p).card : ℤ))) :
    |∑ p ∈ Q, e p| ≤ (Q.card : ℝ) * A +
      R * ∑ t ∈ Finset.range (K+1), ((16 * J.card : ℝ) / L)^t := by
  have hscale := four_subset_union_scale_sum_bounded J Q K hQ hK L hL
  calc
    _ ≤ ∑ p ∈ Q, |e p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ Q, (A + R * L^(-((fourSubsetUnion p).card : ℤ))) := Finset.sum_le_sum hpoint
    _ = (Q.card : ℝ) * A + R * ∑ p ∈ Q, L^(-((fourSubsetUnion p).card : ℤ)) := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by gcongr

#print axioms four_subset_total_error_bound

#print axioms four_subset_union_scale_sum_bounded

#print axioms four_subset_union_size_card_le

#print axioms finite_weighted_fourth_expansion
#print axioms four_subset_patterns_card_le
end PrimeShifts
