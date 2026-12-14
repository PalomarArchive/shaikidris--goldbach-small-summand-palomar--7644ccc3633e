module
public import Goldbach.MarkedMarkerSum
public import MomentConditionedConvergence
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory Set PrimeShifts
open scoped ContDiff SchwartzMap Topology

/-- Under eventual shift admissibility and a bounded total density, the
marked off-diagonal and diagonal errors both vanish after summing markers. -/
theorem integer_marked_summed_block_limits (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M j k : ℕ) (w χ G : ℝ → ℝ) (ρ r C₀ : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (hbudget : (ρ+ρ)+(ρ+ρ) ≤ σ)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (b : ℝ → ℕ)
    (hdata : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ b L < primorial (smallRadiusCutoff L) ∧ 1 ≤ D L ∧
      (D L:ℝ) ≤ Real.exp L ∧ (D L:ℝ) ≤ L^4 ∧
      (∀ x ∈ J L, x ≠ 0 ∧ |x| ≤ D L) ∧
      ((J L).card:ℝ) * (((primorial (smallRadiusCutoff L):ℝ)/
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀) :
    Tendsto (fun L : ℝ => ∑ a ∈ J L,
      integerMarkedOffBlock M j k w χ G ((J L).erase a) σ θ L (b L) a) atTop (𝓝 0) ∧
    Tendsto (fun L : ℝ => ∑ a ∈ J L,
      (integerMarkedDiagBlock M j w χ G ((J L).erase a) σ θ L (b L) a -
        (((J L).erase a).card.choose j:ℝ) *
          (((primorial (smallRadiusCutoff L):ℝ)/
            (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)^(j+1) *
              markedSquareCoefficient M j w χ G)) atTop (𝓝 0) := by
  classical
  have hest := integer_marked_blocks_sum_over_markers σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
    M j k w χ G ρ r C₀ hρ hr hC₀ hw hwc hχ hcut hvanish hG hGc hGs hbudget
  constructor
  · let C : ℝ := C₀ * ∑ t ∈ Finset.range (j+k+1), (4*C₀)^t
    have hC : 0 ≤ C := by dsimp [C]; positivity
    apply tendsto_zero_of_vanishing_plus_small _ (fun _ => 0) C hC tendsto_const_nhds
    intro ε hε
    filter_upwards [hdata,hest ε hε] with L hd he
    rcases hd with ⟨hL,hb,hD,hDexp,hDfour,hshift,hcount⟩
    have hh := (he (J L) (D L) (b L) hL hb hD hDexp hDfour hshift hcount).1
    dsimp [C]
    nlinarith
  · let C : ℝ := C₀ * C₀^j
    have hC : 0 ≤ C := by dsimp [C]; positivity
    apply tendsto_zero_of_vanishing_plus_small _ (fun _ => 0) C hC tendsto_const_nhds
    intro ε hε
    filter_upwards [hdata,hest ε hε] with L hd he
    rcases hd with ⟨hL,hb,hD,hDexp,hDfour,hshift,hcount⟩
    have hh := (he (J L) (D L) (b L) hL hb hD hDexp hDfour hshift hcount).2
    dsimp [C]
    nlinarith

#print axioms integer_marked_summed_block_limits
end GoldbachEvenClasses
