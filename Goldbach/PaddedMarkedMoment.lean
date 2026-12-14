module
public import Goldbach.MarkedTotalMoment
public import Goldbach.PaddedFourthBound
public import MomentWeightedMarker
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory PrimeShifts
open scoped Topology SchwartzMap ContDiff

/-- The total marked moment for every eventually eligible manuscript-radius
padded set has the fixed-cutoff main term, for the stated product tests. -/
theorem padded_marked_moment_tendsto (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M : ℕ) (w χ G : ℝ → ℝ) (ρ r C : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC : 0 ≤ C)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (hgap : (ρ+ρ)+(ρ+ρ) < σ)
    (b : ℝ → ℕ) (S : ℝ → Finset ℕ)
    (helig : ∀ᶠ L : ℝ in atTop, naturalPaddedEligible C L (⌊L^4⌋₊:ℤ) (b L,S L)) :
    Tendsto (fun L : ℝ =>
      let J := signedPadding (S L)
      let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
        (fun n => n % primorial (smallRadiusCutoff L) = b L)
      let d : ℝ := ((primorial (smallRadiusCutoff L):ℝ)/
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L
      (∑ a ∈ J, (∑ n ∈ P, (fullPrimeMarker (((n:ℤ)+a).toNat) L G)^2 *
        (simplexDeletedWeight ⌈Real.exp (ρ*L)⌉₊ n M w χ L J a)^2) / (P.card:ℝ)) -
      ∑ j ∈ Finset.range (M+1), (j+1:ℝ) * ((J.card.choose (j+1):ℕ):ℝ) *
        d^(j+1) * markedSquareCoefficient M j w χ G) atTop (𝓝 0) := by
  let alpha : ℝ := 4*(C+1)
  have ha : 0 < alpha := by dsimp [alpha]; positivity
  have hpad := manuscript_padding_density_tendsto C hC
  have hpadbound : ∀ᶠ L : ℝ in atTop,
      (⌈4*(C+1)/(((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)⌉₊:ℝ) *
        (((primorial (smallRadiusCutoff L):ℝ) /
          (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ alpha+1 := by
    filter_upwards [hpad.eventually (Iio_mem_nhds (show 4*(C+1) < alpha+1 by dsimp [alpha]; linarith))] with L hL
    exact hL.le
  apply integer_total_marked_moment σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
    M w χ G ρ r (alpha+1) hρ hr (by linarith) hw hwc hχ hcut hvanish hG hGc hGs hgap.le
    (fun L => signedPadding (S L)) (fun L => (⌊L^4⌋₊:ℤ)) (fun L => ⌈Real.exp (ρ*L)⌉₊) b
    (fun _ a n => ((n:ℤ)+a).toNat)
  · filter_upwards [helig,fourth_floor_radius_admissible,hpadbound] with L he hd hc
    have hs := signedPadding_good_and_bounded (primorial (smallRadiusCutoff L)) (b L) (S L)
      (⌊L^4⌋₊:ℤ) he.2.1
    refine ⟨hd.1,he.1,hd.2.1,hd.2.2.1,hd.2.2.2,hs.2,?_⟩
    rw [signedPadding_card,he.2.2]
    exact hc
  · filter_upwards [helig,fourth_floor_radius_admissible,fourth_floor_uniform_target_positive θ,
      fourth_ceil_cutoff_le ρ σ hρ.le hgap] with L he hd hp hc
    have hs := signedPadding_good_and_bounded (primorial (smallRadiusCutoff L)) (b L) (S L)
      (⌊L^4⌋₊:ℤ) he.2.1
    refine ⟨hd.1,Nat.le_ceil _,hc,hs.1,?_,?_⟩
    · exact marker_support_from_simplex ⌈Real.exp (ρ*L)⌉₊ L ρ G hd.1 (Nat.le_ceil _) hGs
    · intro a ha n hn
      have hpos := hp n (Finset.mem_filter.mp hn).1 a (hs.2 a ha).2
      refine ⟨(Int.toNat_of_nonneg (le_of_lt hpos)).symm, ?_⟩
      intro hz
      have hh := Int.toNat_of_nonneg (le_of_lt hpos)
      rw [hz] at hh
      simp only [Int.natCast_zero] at hh
      omega

#print axioms padded_marked_moment_tendsto
end GoldbachEvenClasses
