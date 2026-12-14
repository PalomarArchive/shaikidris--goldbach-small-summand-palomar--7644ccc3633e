module
public import Goldbach.ExistTestGap
public import Goldbach.PaddedConditionalObstruction
public import MomentSmoothMarker
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory Set PrimeShifts
open scoped ContDiff Topology

/-- Every eligible padded class has a uniformly positive zero-hit fraction;
the test functions and marker are constructed before the asymptotic limit. -/
theorem padded_zero_hit_obstruction (σ σ₁ θ τ ρ C : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hgap : (ρ+ρ)+(ρ+ρ) < σ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, ∀ (b : ℕ) (S : Finset ℕ),
      naturalPaddedEligible C L (⌊L^4⌋₊:ℤ) (b,S) →
      let J := signedPadding S
      let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
        (fun n => n % primorial (smallRadiusCutoff L) = b)
      δ ≤ ((P.filter (fun n : ℕ => (J.filter (fun a => (((n:ℤ)+a).toNat).Prime)).card = 0)).card:ℝ)/(P.card:ℝ) := by
  obtain ⟨G,hG,hGc,hG0,hGs,_,_⟩ := exists_smooth_prime_marker ρ hρ
  obtain ⟨M,w,χ,r,hr,hw,hwc,hχ,hcut,hvanish,htest⟩ := exists_goldbach_strict_gap_tests ρ C G hρ hC
  exact padded_zero_hit_obstruction_of_test_gap σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
    M w χ G ρ r C hρ hρ1 hr hC hw hwc hχ hcut hvanish hG hGc hG0 hGs hgap htest

#print axioms padded_zero_hit_obstruction
end GoldbachEvenClasses
