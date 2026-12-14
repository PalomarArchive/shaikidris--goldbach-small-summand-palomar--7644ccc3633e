module
public import Goldbach.MarkedBlockBounds
public import MomentConditionedConvergence
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory Set PrimeShifts
open scoped ContDiff SchwartzMap Topology

/-- The marked off-diagonal block tends to zero for any eventually admissible
family with bounded total class density and marker density at most one. -/
theorem integer_marked_off_block_tendsto (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M j k : ℕ) (w χ G : ℝ → ℝ) (ρ r C₀ : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (hbudget : (ρ+ρ)+(ρ+ρ) ≤ σ)
    (J : ℝ → Finset ℤ) (a : ℝ → ℤ) (D : ℝ → ℤ) (b : ℝ → ℕ)
    (hdata : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ a L ∉ J L ∧ b L < primorial (smallRadiusCutoff L) ∧
      1 ≤ D L ∧ (D L:ℝ) ≤ Real.exp L ∧ (D L:ℝ) ≤ L^4 ∧
      (∀ (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = k), S ⊆ J L → T ⊆ J L →
        (∀ i, (Fin.append (fun _ : Fin (1+1) => a L) (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht))) i ≠ 0) ∧
        (∀ i, |(Fin.append (fun _ : Fin (1+1) => a L) (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht))) i| ≤ D L)) ∧
      (∀ (S : Finset ℤ) (hs : S.card = j), S ⊆ J L →
        (∀ i, (Fin.append (fun _ : Fin (1+1) => a L) (Fin.append (S.orderEmbOfFin hs) (S.orderEmbOfFin hs))) i ≠ 0) ∧
        (∀ i, |(Fin.append (fun _ : Fin (1+1) => a L) (Fin.append (S.orderEmbOfFin hs) (S.orderEmbOfFin hs))) i| ≤ D L)) ∧
      (((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ 1 ∧
      (J L).card * (((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀) :
    Tendsto (fun L : ℝ => integerMarkedOffBlock M j k w χ G (J L) σ θ L (b L) (a L)) atTop (𝓝 0) := by
  classical
  have hest := integer_marked_block_bounds σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
    M j k w χ G ρ r hρ hr hw hwc hχ hcut hvanish hG hGc hGs hbudget
  let C : ℝ := ∑ t ∈ Finset.range (j+k+1), (4*C₀)^t
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply tendsto_zero_of_vanishing_plus_small _ (fun _ => 0) C hC tendsto_const_nhds
  intro ε hε
  filter_upwards [hdata,hest ε hε] with L hd he
  rcases hd with ⟨hL,ha,hb,hD,hDexp,hDsq,hshift,hshiftD,hdone,hbudget'⟩
  have hh := (he (a L) (J L) (D L) (b L) ha hb hD hDexp hDsq hshift hshiftD).1
  let d : ℝ := ((primorial (smallRadiusCutoff L):ℝ) /
    (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hbase : 4*(J L).card*d ≤ 4*C₀ := by nlinarith
  have hbase0 : 0 ≤ 4*((J L).card:ℝ)*d := by positivity
  have hgeom : (∑ t ∈ Finset.range (j+k+1), (4*((J L).card:ℝ)*d)^t) ≤ C := by
    dsimp [C]
    exact Finset.sum_le_sum (fun t ht => pow_le_pow_left₀ hbase0 hbase t)
  have hsmall : d * ε ≤ ε := by nlinarith
  have herr : (d * ε) * (∑ t ∈ Finset.range (j+k+1), (4*((J L).card:ℝ)*d)^t) ≤ ε*C :=
    mul_le_mul hsmall hgeom (by positivity) hε.le
  dsimp only [d] at herr
  exact le_trans hh (by simpa only [zero_add] using herr)

#print axioms integer_marked_off_block_tendsto
end GoldbachEvenClasses
