module
public import Goldbach.PairedPointBound
public import MomentUnionBounded
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory Set PrimeShifts
open scoped Topology SchwartzMap ContDiff

/-- Uniform off-diagonal integer-correlation errors sum with a geometric
union-size bound, without charging a separate error to each pair. -/
theorem integer_offdiagonal_sum_bound (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M j k : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hvanish : ∀ x, x < r → w x = 0)
    (hbudget : ρ+ρ ≤ σ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (Q : Finset (Finset ℤ × Finset ℤ)) (D : ℤ) (b : ℕ),
      Q ⊆ J.powerset.product J.powerset →
      (∀ p ∈ Q, p.1.card = j ∧ p.2.card = k ∧ p.1 ≠ p.2) →
      b < primorial (smallRadiusCutoff L) → 1 ≤ D → (D:ℝ) ≤ Real.exp L → (D:ℝ) ≤ L^4 →
      (∀ (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = k), (S,T) ∈ Q →
        (∀ i, (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i ≠ 0) ∧
        (∀ i, |(Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i| ≤ D)) →
      let W := primorial (smallRadiusCutoff L)
      let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
      |∑ p ∈ Q, integerFixedPairedCorrelation M j k w χ σ θ L b p.1 p.2| ≤
        ε * ∑ t ∈ Finset.range (j+k+1), (4*(J.card:ℝ)*d)^t := by
  classical
  have hpoint := integer_unequal_subset_point_bound σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
    M j k w χ ρ r hρ hr hw hwc hχ hcut hvanish hbudget
  intro ε hε
  filter_upwards [hpoint ε hε, eventually_gt_atTop (0:ℝ)] with L hL hLpos
  intro J Q D b hQ hdim hb hD hDexp hDsq hshift
  let W := primorial (smallRadiusCutoff L)
  let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
  have hW : 0 < W := primorial_pos _
  have hφ : 0 < (Nat.totient W:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW
  have hd : 0 < d := by dsimp [d]; positivity
  have hK : ∀ p ∈ Q, (p.1 ∪ p.2).card ≤ j+k := by
    intro p hp
    obtain ⟨hs,ht,_⟩ := hdim p hp
    simpa [hs,ht] using Finset.card_union_le p.1 p.2
  let e : Finset ℤ × Finset ℤ → ℝ := fun p => integerFixedPairedCorrelation M j k w χ σ θ L b p.1 p.2
  have hpoint' : ∀ p ∈ Q, |e p| ≤ 0 + ε * (1/d)^(-((p.1 ∪ p.2).card : ℤ)) := by
    intro p hp
    obtain ⟨hs,ht,hne⟩ := hdim p hp
    obtain ⟨hnz,hbound⟩ := hshift p.1 p.2 hs ht hp
    have he := hL p.1 p.2 hs ht hne D b hb hD hDexp hDsq hnz hbound
    dsimp only at he
    change |e p| ≤ d^((p.1 ∪ p.2).card) * ε at he
    have hinv : (1/d)^(-((p.1 ∪ p.2).card : ℤ)) = d^((p.1 ∪ p.2).card) := by
      simp [one_div, zpow_neg, zpow_natCast, ← inv_pow]
    rw [hinv]
    simpa only [zero_add, mul_comm] using he
  have hsum := subsetPairs_total_error_bound_bounded J Q (j+k) hQ hK (1/d) 0 ε
    (one_div_pos.mpr hd) hε.le e hpoint'
  simpa only [e,d,W,mul_zero,zero_add,one_div,div_eq_mul_inv,one_mul,inv_inv] using hsum

#print axioms integer_offdiagonal_sum_bound
end GoldbachEvenClasses
