module
public import Goldbach.UniformPaddedMarked
public import Goldbach.PaddedHitMajorant
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory PrimeShifts
open scoped Topology SchwartzMap ContDiff

/-- The actual prime-hit weighted square has the evaluated marked main
term as a uniform asymptotic upper bound on every eligible padded class. -/
theorem padded_hit_moment_uniform_upper (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M : ℕ) (w χ G : ℝ → ℝ) (ρ r C : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hr : 0 < r) (hC : 0 ≤ C)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hG0 : G 0 = 1)
    (hGs : ∀ x, ρ ≤ x → G x = 0) (hgap : (ρ+ρ)+(ρ+ρ) < σ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ (b : ℕ) (S : Finset ℕ),
      naturalPaddedEligible C L (⌊L^4⌋₊:ℤ) (b,S) →
      let J := signedPadding S
      let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
        (fun n => n % primorial (smallRadiusCutoff L) = b)
      let d : ℝ := ((primorial (smallRadiusCutoff L):ℝ)/
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L
      (∑ n ∈ P, (((J.filter (fun a => (((n:ℤ)+a).toNat).Prime)).card:ℕ):ℝ) *
        (fullSimplexDivisorWeight n M w χ L J)^2) / (P.card:ℝ) ≤
      (∑ j ∈ Finset.range (M+1), (j+1:ℝ) * ((J.card.choose (j+1):ℕ):ℝ) *
        d^(j+1) * markedSquareCoefficient M j w χ G) + ε := by
  classical
  have hmajor := padded_hit_moment_le_marked_uniform θ ρ C hρ hρ1 hC M w χ G hcut hG0 hGs
  have hmoment := padded_marked_moment_uniform σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
    M w χ G ρ r C hρ hr hC hw hwc hχ hcut hvanish hG hGc hGs hgap
  intro ε hε
  filter_upwards [hmajor,hmoment ε hε] with L ha hb
  intro b S helig
  have hh := ha b S helig
  have he := hb b S helig
  dsimp only [paddedMarkedError] at he
  dsimp only at hh ⊢
  have hu := (abs_lt.mp he).2
  linarith

#print axioms padded_hit_moment_uniform_upper
end GoldbachEvenClasses
