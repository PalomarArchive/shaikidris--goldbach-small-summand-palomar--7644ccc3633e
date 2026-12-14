module
public import Goldbach.SecondMomentFromBlocks
public import Goldbach.MomentBlockLimits
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory Set PrimeShifts
open scoped ContDiff SchwartzMap Topology

/-- The actual normalized integer-block second moment has its finite diagonal
main term under the displayed geometry and class-density conditions. -/
theorem integer_second_moment_of_uniform_bounds (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M : ℕ) (w χ : ℝ → ℝ) (ρ r C₀ : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hvanish : ∀ x, x < r → w x = 0)
    (hbudget : ρ+ρ ≤ σ) (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (N b : ℝ → ℕ)
    (hbase : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ Real.exp (ρ*L) ≤ N L ∧ (N L)*(N L) ≤ ⌈Real.exp (σ*L)⌉₊ ∧
      (∀ a ∈ J L, shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L) a) ∧
      (∀ n ∈ (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
        (fun n => n % primorial (smallRadiusCutoff L) = b L), ∀ a ∈ J L, (n:ℤ)+a ≠ 0))
    (hdata : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ Real.exp L ∧ (D L : ℝ) ≤ L^4 ∧
      (∀ a ∈ J L, a ≠ 0 ∧ |a| ≤ D L) ∧
      b L < primorial (smallRadiusCutoff L) ∧
      (J L).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀) :
    Tendsto (fun L : ℝ =>
      let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
        (fun n => n % primorial (smallRadiusCutoff L) = b L)
      (∑ n ∈ P, (fullSimplexDivisorWeight n M w χ L (J L))^2) / (P.card:ℝ) -
        ∑ j ∈ Finset.range (M+1), integerClassMain M j w χ (J L) L) atTop (𝓝 0) := by
  apply integer_second_moment_of_block_limits M w χ σ θ ρ J N b hcut hbase
  · intro j hj
    exact integer_diag_block_tendsto σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
      M j w χ ρ r C₀ hρ hr hC₀ hw hwc hχ hcut hvanish hbudget J D b hdata
  · intro j hj k hk
    exact integer_off_block_tendsto σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
      M j k w χ ρ r C₀ hρ hr hC₀ hw hwc hχ hcut hvanish hbudget J D b hdata

#print axioms integer_second_moment_of_uniform_bounds
end GoldbachEvenClasses
