module
public import EulerProductLipschitz
@[expose] public section

namespace PrimeShifts
open Finset

/-- The product remainder after its constant and linear terms is exactly
the sum of all subset monomials of degree at least two. -/
theorem product_quadratic_remainder_eq {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (a : ι → ℂ) :
    (∏ i ∈ S, (1 + a i)) - 1 - ∑ i ∈ S, a i =
      ∑ U ∈ S.powerset.filter (fun U => 2 ≤ U.card), ∏ i ∈ U, a i := by
  classical
  let T := S.powerset.erase ∅
  have hone : T.filter (fun U => U.card = 1) = S.powersetCard 1 := by
    ext U
    simp only [T, mem_filter, mem_erase, mem_powerset, mem_powersetCard]
    constructor
    · rintro ⟨⟨hne, hsub⟩, hcard⟩
      exact ⟨hsub, hcard⟩
    · rintro ⟨hsub, hcard⟩
      refine ⟨⟨?_, hsub⟩, hcard⟩
      intro he
      subst U
      simp at hcard
  have hlarge : T.filter (fun U => ¬U.card = 1) =
      S.powerset.filter (fun U => 2 ≤ U.card) := by
    ext U
    simp only [T, mem_filter, mem_erase, mem_powerset]
    have hz : U ≠ ∅ ↔ 0 < U.card := by
      simpa only [Finset.nonempty_iff_ne_empty] using (Finset.card_pos (s := U)).symm
    constructor
    · rintro ⟨⟨hne, hsub⟩, hcard⟩
      exact ⟨hsub, by have hp := hz.mp hne; omega⟩
    · rintro ⟨hsub, hcard⟩
      refine ⟨⟨hz.mpr (by omega), hsub⟩, ?_⟩
      omega
  have hsplit := Finset.sum_filter_add_sum_filter_not T (fun U => U.card = 1)
    (fun U => ∏ i ∈ U, a i)
  rw [hone, hlarge, Finset.powersetCard_one, Finset.sum_map] at hsplit
  have herase := Finset.sum_erase_add (f := fun U : Finset ι => ∏ i ∈ U, a i)
    (s := S.powerset) (a := ∅) (by simp)
  simp only [Finset.prod_empty] at herase
  rw [Finset.prod_one_add]
  dsimp [T] at hsplit
  simp only [Finset.prod_singleton] at hsplit
  linear_combination -herase - hsplit

/-- The difference of first-order product remainders has the extra small
factor needed for uniform good-prime variation estimates. -/
theorem product_quadratic_remainder_lipschitz {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (a b : ι → ℂ) (r d : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hd : 0 ≤ d)
    (ha : ∀ i ∈ S, ‖a i‖ ≤ r) (hb : ∀ i ∈ S, ‖b i‖ ≤ r)
    (hab : ∀ i ∈ S, ‖a i - b i‖ ≤ d) :
    ‖((∏ i ∈ S, (1 + a i)) - 1 - ∑ i ∈ S, a i) -
      ((∏ i ∈ S, (1 + b i)) - 1 - ∑ i ∈ S, b i)‖ ≤
      (2 : ℝ)^S.card * S.card * d * r := by
  classical
  rw [product_quadratic_remainder_eq, product_quadratic_remainder_eq, ← Finset.sum_sub_distrib]
  let T := S.powerset.filter (fun U => 2 ≤ U.card)
  have ht : T.card ≤ 2^S.card := by
    calc
      _ ≤ S.powerset.card := Finset.card_filter_le _ _
      _ = _ := Finset.card_powerset _
  have hmono (U : Finset ι) (hU : U ∈ T) :
      ‖(∏ i ∈ U, a i) - ∏ i ∈ U, b i‖ ≤ (S.card : ℝ) * d * r := by
    have hU' := Finset.mem_filter.mp hU
    have hsub : U ⊆ S := Finset.mem_powerset.mp hU'.1
    have hcard : U.card ≤ S.card := Finset.card_le_card hsub
    have hx := small_product_lipschitz U a b r d hr hr1 hd hU'.2
      (fun i hi => ha i (hsub hi)) (fun i hi => hb i (hsub hi))
      (fun i hi => hab i (hsub hi))
    apply hx.trans
    have hcast : (U.card : ℝ) ≤ S.card := by exact_mod_cast hcard
    gcongr
  calc
    _ ≤ ∑ U ∈ T, ‖(∏ i ∈ U, a i) - ∏ i ∈ U, b i‖ := norm_sum_le _ _
    _ ≤ ∑ _U ∈ T, ((S.card : ℝ) * d * r) := Finset.sum_le_sum hmono
    _ = T.card * ((S.card : ℝ) * d * r) := by simp
    _ ≤ (2 : ℝ)^S.card * S.card * d * r := by
      have ht' : (T.card : ℝ) ≤ (2 : ℝ)^S.card := by exact_mod_cast ht
      have hnonneg : 0 ≤ (S.card : ℝ) * d * r := by positivity
      have hx := mul_le_mul_of_nonneg_right ht' hnonneg
      nlinarith

/-- At scale 1/q, the variation of the quadratic remainder is uniformly
O(ε/q²). -/
theorem scaled_product_remainder_lipschitz {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (z w : ι → ℂ) (q ε : ℝ) (hq : 1 ≤ q) (hε : 0 ≤ ε)
    (hz : ∀ i ∈ S, ‖z i‖ ≤ 1) (hw : ∀ i ∈ S, ‖w i‖ ≤ 1)
    (hzw : ∀ i ∈ S, ‖z i - w i‖ ≤ ε) :
    ‖((∏ i ∈ S, (1 + z i / (q : ℂ))) - 1 - ∑ i ∈ S, z i / (q : ℂ)) -
      ((∏ i ∈ S, (1 + w i / (q : ℂ))) - 1 - ∑ i ∈ S, w i / (q : ℂ))‖ ≤
      ((2 : ℝ)^S.card * S.card * ε) / q^2 := by
  have hq0 : 0 < q := by linarith
  have hnq : ‖(q : ℂ)‖ = q := by simp [Real.norm_eq_abs, abs_of_pos hq0]
  have hr : 0 ≤ 1 / q := by positivity
  have hr1 : 1 / q ≤ 1 := (div_le_one hq0).2 hq
  have hd : 0 ≤ ε / q := div_nonneg hε hq0.le
  have ha (i : ι) (hi : i ∈ S) : ‖z i / (q : ℂ)‖ ≤ 1 / q := by
    rw [norm_div, hnq]
    exact div_le_div_of_nonneg_right (hz i hi) hq0.le
  have hb (i : ι) (hi : i ∈ S) : ‖w i / (q : ℂ)‖ ≤ 1 / q := by
    rw [norm_div, hnq]
    exact div_le_div_of_nonneg_right (hw i hi) hq0.le
  have hab (i : ι) (hi : i ∈ S) : ‖z i / (q : ℂ) - w i / (q : ℂ)‖ ≤ ε / q := by
    rw [← sub_div, norm_div, hnq]
    exact div_le_div_of_nonneg_right (hzw i hi) hq0.le
  have h := product_quadratic_remainder_lipschitz S (fun i => z i / (q : ℂ))
    (fun i => w i / (q : ℂ)) (1 / q) (ε / q) hr hr1 hd ha hb hab
  convert h using 1
  ring

#print axioms scaled_product_remainder_lipschitz
#print axioms product_quadratic_remainder_lipschitz
#print axioms product_quadratic_remainder_eq
end PrimeShifts
