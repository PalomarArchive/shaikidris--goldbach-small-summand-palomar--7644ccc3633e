module
public import Goldbach.FourthMomentBound
public import Goldbach.FourthCutoffAlignment
public import Goldbach.UniformTargetGeometry
public import Goldbach.PaddedEligibility
public import Goldbach.PaddingDensityLimit
public import Goldbach.SignedPadding
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory PrimeShifts
open scoped Topology SchwartzMap ContDiff

/-- The actual normalized unweighted fourth moment for a natural
padded set on a residue class. -/
noncomputable def naturalPaddedFourthMomentValue (θ : ℝ) (M : ℕ) (w χ : ℝ → ℝ)
    (L : ℝ) (b : ℕ) (S : Finset ℕ) : ℝ := by
  classical
  let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
    (fun n => n % primorial (smallRadiusCutoff L) = b)
  exact (∑ n ∈ P, (fullSimplexDivisorWeight n M w χ L (signedPadding S))^4) / (P.card:ℝ)

/-- The fourth moments of all manuscript-radius eligible padded sets are
bounded by one constant and one eventual threshold. -/
theorem manuscript_padded_fourth_moment_uniform (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M : ℕ) (w χ : ℝ → ℝ) (ρ C : ℝ) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hgap : (ρ+ρ)+(ρ+ρ) < σ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ L : ℝ in atTop, ∀ (b : ℕ) (S : Finset ℕ),
      naturalPaddedEligible C L (⌊L^4⌋₊:ℤ) (b,S) →
      |naturalPaddedFourthMomentValue θ M w χ L b S| ≤ H := by
  let alpha : ℝ := 4*(C+1)
  have ha : 0 < alpha := by dsimp [alpha]; positivity
  obtain ⟨H,hH,hbound⟩ := integer_fourth_moment_uniform_bound σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
    M w χ ρ (alpha+1) hρ (by linarith) hw hwc hχ hcut hgap.le
  refine ⟨H,hH,?_⟩
  have hpad := manuscript_padding_density_tendsto C hC
  have hpadbound : ∀ᶠ L : ℝ in atTop,
      (⌈4*(C+1)/(((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)⌉₊:ℝ) *
        (((primorial (smallRadiusCutoff L):ℝ) /
          (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ alpha+1 := by
    filter_upwards [hpad.eventually (Iio_mem_nhds (show 4*(C+1) < alpha+1 by dsimp [alpha]; linarith))] with L hL
    exact hL.le
  filter_upwards [hbound,fourth_floor_radius_admissible,
    fourth_floor_uniform_target_positive θ, fourth_ceil_cutoff_le ρ σ hρ.le hgap,
    hpadbound] with L hL hd hp hc hsize
  intro b S helig
  have hs := signedPadding_good_and_bounded (primorial (smallRadiusCutoff L)) b S
    (⌊L^4⌋₊:ℤ) helig.2.1
  have hcard : ((signedPadding S).card:ℝ) *
      (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ alpha+1 := by
    rw [signedPadding_card, helig.2.2]
    exact hsize
  have hnz : ∀ n ∈ (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
      (fun n => n % primorial (smallRadiusCutoff L) = b),
      ∀ a ∈ signedPadding S, (n:ℤ)+a ≠ 0 := by
    intro n hn a ha'
    exact ne_of_gt (hp n (Finset.mem_filter.mp hn).1 a (hs.2 a ha').2)
  have hh := hL (signedPadding S) (⌊L^4⌋₊:ℤ) ⌈Real.exp (ρ*L)⌉₊ b
    hd.1 helig.1 hd.2.1 hd.2.2.1 hd.2.2.2 hs.2 (Nat.le_ceil _) hc hs.1 hnz hcard
  simpa only [naturalPaddedFourthMomentValue] using hh

#print axioms manuscript_padded_fourth_moment_uniform
end GoldbachEvenClasses
