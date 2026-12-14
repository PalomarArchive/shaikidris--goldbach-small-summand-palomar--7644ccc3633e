module
public import Goldbach.DimensionSplit
public import Goldbach.PairedOffDiagonalAggregate
public import Goldbach.PairedDiagonalAggregate
public import MomentConditionedConvergence
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory Set PrimeShifts
open scoped ContDiff SchwartzMap Topology

/-- Uniform off-diagonal integer-correlation bounds vanish when the total
class-density parameter stays bounded. -/
theorem integer_off_block_tendsto (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M j k : ℕ) (w χ : ℝ → ℝ) (ρ r C₀ : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hvanish : ∀ x, x < r → w x = 0)
    (hbudget : ρ+ρ ≤ σ) (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (b : ℝ → ℕ)
    (hdata : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ Real.exp L ∧ (D L : ℝ) ≤ L^4 ∧
      (∀ a ∈ J L, a ≠ 0 ∧ |a| ≤ D L) ∧
      b L < primorial (smallRadiusCutoff L) ∧
      (J L).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀) :
    Tendsto (fun L : ℝ => integerOffBlock M j k w χ (J L) σ θ L (b L)) atTop (𝓝 0) := by
  classical
  have hest := integer_offdiagonal_sum_bound σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
    M j k w χ ρ r hρ hr hw hwc hχ hcut hvanish hbudget
  let G : ℝ := ∑ t ∈ Finset.range (j+k+1), (4*C₀)^t
  have hG : 0 ≤ G := by dsimp [G]; positivity
  apply tendsto_zero_of_vanishing_plus_small _ (fun _ => 0) G hG tendsto_const_nhds
  intro ε hε
  filter_upwards [hdata,hest ε hε] with L hd he
  rcases hd with ⟨hL,hD,hDexp,hDsq,hshift,hb,hbudget'⟩
  let Q := ((J L).powerset.filter (fun S => S.card = j)).product
    ((J L).powerset.filter (fun T => T.card = k)) |>.filter (fun p => p.1 ≠ p.2)
  have hQ : Q ⊆ (J L).powerset.product (J L).powerset := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).1
    have ⟨hs,ht⟩ := Finset.mem_product.mp hp'
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hs).1,(Finset.mem_filter.mp ht).1⟩
  have hdim : ∀ p ∈ Q, p.1.card = j ∧ p.2.card = k ∧ p.1 ≠ p.2 := by
    intro p hp
    have ⟨hp',hne⟩ := Finset.mem_filter.mp hp
    have ⟨hs,ht⟩ := Finset.mem_product.mp hp'
    exact ⟨(Finset.mem_filter.mp hs).2,(Finset.mem_filter.mp ht).2,hne⟩
  have hsh : ∀ (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = k), (S,T) ∈ Q →
      (∀ i, (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i ≠ 0) ∧
      (∀ i, |(Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i| ≤ D L) := by
    intro S T hs ht hp
    have hp' := hQ hp
    have ⟨hS,hT⟩ := Finset.mem_product.mp hp'
    exact appended_subset_shifts_bounded (J L) S T (D L) hs ht
      (Finset.mem_powerset.mp hS) (Finset.mem_powerset.mp hT)
      (fun a ha => (hshift a ha).1) (fun a ha => (hshift a ha).2)
  have hh := he (J L) Q (D L) (b L) hQ hdim hb hD hDexp hDsq hsh
  let d : ℝ := ((primorial (smallRadiusCutoff L):ℝ) /
    (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hbase : 4*(J L).card*d ≤ 4*C₀ := by nlinarith
  have hbase0 : 0 ≤ 4*((J L).card:ℝ)*d := by positivity
  have hgeom : (∑ t ∈ Finset.range (j+k+1), (4*((J L).card:ℝ)*d)^t) ≤ G := by
    dsimp [G]
    exact Finset.sum_le_sum (fun t ht => pow_le_pow_left₀ hbase0 hbase t)
  dsimp only [integerOffBlock, Q, d] at hh hgeom ⊢
  exact le_trans hh (by simpa only [zero_add] using mul_le_mul_of_nonneg_left hgeom hε.le)

/-- The diagonal integer-correlation error tends to zero under the same
bounded class-density condition. -/
theorem integer_diag_block_tendsto (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M j : ℕ) (w χ : ℝ → ℝ) (ρ r C₀ : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hvanish : ∀ x, x < r → w x = 0)
    (hbudget : ρ+ρ ≤ σ) (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (b : ℝ → ℕ)
    (hdata : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ Real.exp L ∧ (D L : ℝ) ≤ L^4 ∧
      (∀ a ∈ J L, a ≠ 0 ∧ |a| ≤ D L) ∧
      b L < primorial (smallRadiusCutoff L) ∧
      (J L).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀) :
    Tendsto (fun L : ℝ => integerDiagBlock M j w χ (J L) σ θ L (b L) -
      integerClassMain M j w χ (J L) L) atTop (𝓝 0) := by
  classical
  have hest := integer_diagonal_sum_bound σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
    M j w χ ρ r hρ hr hw hwc hχ hcut hvanish hbudget
  apply tendsto_zero_of_vanishing_plus_small _ (fun _ => 0) (C₀^j) (by positivity) tendsto_const_nhds
  intro ε hε
  filter_upwards [hdata,hest ε hε] with L hd he
  rcases hd with ⟨hL,hD,hDexp,hDsq,hshift,hb,hbudget'⟩
  have hh := he (J L) (D L) (b L) hb hD hDexp hDsq
    (fun a ha => (hshift a ha).1) (fun a ha => (hshift a ha).2)
  let d : ℝ := ((primorial (smallRadiusCutoff L):ℝ) /
    (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hchoose : (((J L).card.choose j : ℕ):ℝ) ≤ ((J L).card:ℝ)^j := by
    exact_mod_cast Nat.choose_le_pow (J L).card j
  have hp : (((J L).card.choose j : ℕ):ℝ) * d^j ≤ C₀^j := by
    calc
      _ ≤ ((J L).card:ℝ)^j*d^j := mul_le_mul_of_nonneg_right hchoose (pow_nonneg hd0 _)
      _ = (((J L).card:ℝ)*d)^j := by rw [mul_pow]
      _ ≤ C₀^j := pow_le_pow_left₀ (mul_nonneg (by positivity) hd0) hbudget' j
  dsimp only [integerDiagBlock, integerClassMain, d] at hh hp ⊢
  exact le_trans hh (by simpa only [zero_add, mul_comm] using mul_le_mul_of_nonneg_right hp hε.le)

#print axioms integer_off_block_tendsto
#print axioms integer_diag_block_tendsto
end GoldbachEvenClasses
