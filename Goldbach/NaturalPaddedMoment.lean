module
public import Goldbach.SignedPadding
public import Goldbach.SecondMomentPadded
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory Set PrimeShifts
open scoped ContDiff SchwartzMap Topology

/-- The padded second-moment limit stated for the manuscript's positive
natural offsets and their unit complements in the selected class. -/
theorem natural_padded_integer_second_moment_tendsto (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M : ℕ) (w χ : ℝ → ℝ) (ρ r C : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC : 0 ≤ C)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hvanish : ∀ x, x < r → w x = 0)
    (hgap : ρ+ρ < σ) (S : ℝ → Finset ℕ) (D : ℝ → ℤ) (b : ℝ → ℕ)
    (hD : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ Real.exp L ∧ (D L : ℝ) ≤ L^4 ∧
      b L < primorial (smallRadiusCutoff L))
    (hS : ∀ᶠ L : ℝ in atTop, ∀ s ∈ S L,
      0 < s ∧ (s:ℤ) ≤ D L ∧ IsUnit ((b L:ZMod (primorial (smallRadiusCutoff L))) -
        (s:ZMod (primorial (smallRadiusCutoff L)))))
    (hcard : ∀ᶠ L : ℝ in atTop,
      (S L).card = ⌈4*(C+1)/(((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)⌉₊) :
    Tendsto (fun L : ℝ =>
      let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
        (fun n => n % primorial (smallRadiusCutoff L) = b L)
      (∑ n ∈ P, (fullSimplexDivisorWeight n M w χ L (signedPadding (S L)))^2) / (P.card:ℝ))
      atTop (𝓝 (∑ j ∈ Finset.range (M+1),
        ((4*(C+1))^j / (j.factorial:ℝ)) *
          (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
            (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ))) := by
  apply padded_integer_second_moment_tendsto σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
    M w χ ρ r C hρ hr hC hw hwc hχ hcut hvanish hgap (fun L => signedPadding (S L)) D b
  · filter_upwards [hS] with L hs
    exact (signedPadding_good_and_bounded _ _ _ _ hs).1
  · filter_upwards [hD,hS] with L hd hs
    exact ⟨hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.1,
      (signedPadding_good_and_bounded _ _ _ _ hs).2,hd.2.2.2.2⟩
  · filter_upwards [hcard] with L hc
    simpa only [signedPadding_card] using hc

#print axioms natural_padded_integer_second_moment_tendsto
end GoldbachEvenClasses
