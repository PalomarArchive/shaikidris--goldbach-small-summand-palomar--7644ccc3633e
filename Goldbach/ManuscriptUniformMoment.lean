module
public import Goldbach.PaddedEligibility
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory Set PrimeShifts
open scoped ContDiff SchwartzMap Topology

/-- For the manuscript's actual fourth-power radius, one threshold controls
the natural padded second moment across every eligible class and set. -/
theorem manuscript_padded_second_moment_uniform (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M : ℕ) (w χ : ℝ → ℝ) (ρ r C : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC : 0 ≤ C)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hvanish : ∀ x, x < r → w x = 0)
    (hgap : ρ+ρ < σ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ (b : ℕ) (S : Finset ℕ),
      naturalPaddedEligible C L (⌊L^4⌋₊:ℤ) (b,S) →
      |naturalPaddedMomentValue θ M w χ L b S -
        (∑ j ∈ Finset.range (M+1), ((4*(C+1))^j / (j.factorial:ℝ)) *
          (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
            (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ))| < ε := by
  exact natural_padded_second_moment_uniform σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
    M w χ ρ r C hρ hr hC hw hwc hχ hcut hvanish hgap
    (fun L => (⌊L^4⌋₊:ℤ)) fourth_floor_radius_admissible
    (natural_padded_eligible_exists C hC)

#print axioms manuscript_padded_second_moment_uniform
end GoldbachEvenClasses
