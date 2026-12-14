module
public import Goldbach.PaddedHitBound
public import Goldbach.PaddingBinomialLimit
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory PrimeShifts
open scoped Topology SchwartzMap ContDiff

/-- Uniform prime-hit moment upper bound with the limiting padded-binomial
coefficient, for the stated fixed-cutoff product tests. -/
theorem padded_hit_moment_uniform_limiting_upper (σ σ₁ θ τ : ℝ)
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
      (∑ n ∈ P, (((J.filter (fun a => (((n:ℤ)+a).toNat).Prime)).card:ℕ):ℝ) *
        (fullSimplexDivisorWeight n M w χ L J)^2) / (P.card:ℝ) ≤
      (∑ j ∈ Finset.range (M+1), (j+1:ℝ) *
        ((4*(C+1))^(j+1) / ((j+1).factorial:ℝ)) * markedSquareCoefficient M j w χ G) + ε := by
  classical
  let alpha : ℝ := 4*(C+1)
  have ha : 0 < alpha := by dsimp [alpha]; positivity
  let d : ℝ → ℝ := fun L => ((primorial (smallRadiusCutoff L):ℝ) /
    (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L
  have hd : Tendsto d atTop (𝓝 0) := manuscript_class_density_tendsto_zero
  have hdp : ∀ᶠ L : ℝ in atTop, 0 < d L := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    have hW : 0 < primorial (smallRadiusCutoff L) := primorial_pos _
    have hφ : 0 < (Nat.totient (primorial (smallRadiusCutoff L)):ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hW
    dsimp [d]
    positivity
  let main : ℝ → ℝ := fun L => ∑ j ∈ Finset.range (M+1), (j+1:ℝ) *
    (((⌈alpha / d L⌉₊.choose (j+1):ℕ):ℝ) * (d L)^(j+1)) * markedSquareCoefficient M j w χ G
  let target : ℝ := ∑ j ∈ Finset.range (M+1), (j+1:ℝ) *
    (alpha^(j+1) / ((j+1).factorial:ℝ)) * markedSquareCoefficient M j w χ G
  have hmain : Tendsto main atTop (𝓝 target) := by
    dsimp [main,target]
    apply tendsto_finsetSum
    intro j hj
    have hh := ceil_padding_binomial_tendsto alpha ha d hdp hd (j+1)
    exact ((tendsto_const_nhds.mul hh).mul tendsto_const_nhds)
  have hupper := padded_hit_moment_uniform_upper σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
    M w χ G ρ r C hρ hρ1 hr hC hw hwc hχ hcut hvanish hG hGc hG0 hGs hgap
  intro ε hε
  have hhalf : 0 < ε/2 := by positivity
  have hclose := hmain.eventually (Iio_mem_nhds (show target < target+ε/2 by linarith))
  filter_upwards [hupper (ε/2) hhalf,hclose] with L hu hm
  intro b S helig
  have hh := hu b S helig
  have hc : (signedPadding S).card = ⌈alpha/d L⌉₊ := by
    rw [signedPadding_card,helig.2.2]
  dsimp only at hh ⊢
  have hmeq : (∑ j ∈ Finset.range (M+1), (j+1:ℝ) *
      (((signedPadding S).card.choose (j+1):ℕ):ℝ) * (d L)^(j+1) * markedSquareCoefficient M j w χ G) = main L := by
    dsimp [main]
    rw [hc]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  change _ ≤ (∑ j ∈ Finset.range (M+1), (j+1:ℝ) *
    (((signedPadding S).card.choose (j+1):ℕ):ℝ) * (d L)^(j+1) * markedSquareCoefficient M j w χ G) + ε/2 at hh
  rw [hmeq] at hh
  change _ ≤ target + ε
  linarith

#print axioms padded_hit_moment_uniform_limiting_upper
end GoldbachEvenClasses
