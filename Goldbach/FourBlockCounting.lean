module
public import Goldbach.CountingDivisorMatch
public import MomentFourthExtension
public import CorrelationSimplexSupport
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory PrimeShifts
open scoped Topology SchwartzMap ContDiff

/-- One Fourier weight gives the conditioned integer four-block
correlation asymptotic for every admissible family of classes and shifts. -/
theorem four_block_integer_count_all_families (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M j k l m : ℕ) (w χ : ℝ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hbudget : (ρ+ρ)+(ρ+ρ) ≤ σ) :
    ∃ A : 𝓢((Fin ((j+k)+(l+m)) → ℝ), ℂ),
      ∀ (b : ℝ → ℕ) (h : ℝ → Fin ((j+k)+(l+m)) → ℤ) (D : ℝ → ℤ),
      (∀ᶠ L : ℝ in atTop, b L < primorial (smallRadiusCutoff L)) →
      (∀ᶠ L : ℝ in atTop,
        1 ≤ D L ∧ (D L : ℝ) ≤ Real.exp L ∧ (D L : ℝ) ≤ L^4 ∧
        (∀ i, h L i ≠ 0) ∧ (∀ i, |h L i| ≤ D L)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
        let W := primorial (smallRadiusCutoff L)
        let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
          (fun n => n % W = b L)
        let T := (boundedCorrelationTuples ((j+k)+(l+m)) ⌈Real.exp (σ*L)⌉₊).filter
          (fun d => ∀ i, (d i).Coprime W)
        let g := correlationPairTest
          (correlationPairTest (truncatedCumulativeSimplexTest M w χ L j)
            (truncatedCumulativeSimplexTest M w χ L k))
          (correlationPairTest (truncatedCumulativeSimplexTest M w χ L l)
            (truncatedCumulativeSimplexTest M w χ L m))
        let B : ℂ := ((W : ℂ) / (Nat.totient W : ℂ)) ^ (shiftValues (h L)).card
        let scale : ℂ := (L:ℂ)^(-((shiftValues (h L)).card:ℤ))
        let main : ℂ := (scale*B) * ∫ y, A y * repeatedCoordinateKernel (h L) y
        |(∑ n ∈ P, ∑ d ∈ T.filter (fun d => correlationCompatible (h L) d n),
          divisorCoefficient g d) / (P.card:ℝ) - main.re| ≤ ‖scale*B‖ * ε := by
  classical
  obtain ⟨F,hF,hFc,hFs,hFm⟩ := exists_four_simplex_test_extension M j k l m w χ ρ hρ hw hwc hχ hcut
  let Fr : EuclideanSpace ℝ (Fin ((j+k)+(l+m))) → ℝ := fun z => F (WithLp.ofLp z)
  let Fc : EuclideanSpace ℝ (Fin ((j+k)+(l+m))) → ℂ := fun z => (Fr z : ℂ)
  have hFr : ContDiff ℝ ∞ Fr := hF.comp PiLp.contDiff_ofLp
  have hFrc : HasCompactSupport Fr := hFc.comp_homeomorph (PiLp.homeomorph 2 (fun _ : Fin ((j+k)+(l+m)) => ℝ))
  have hFcs : ContDiff ℝ ∞ Fc := Complex.ofRealCLM.contDiff.comp hFr
  have hFcc : HasCompactSupport Fc := by
    change HasCompactSupport (Complex.ofRealCLM ∘ Fr)
    exact hFrc.comp_left rfl
  obtain ⟨A,hrep⟩ := compact_test_damped_fourier Fc hFcc hFcs
  have hSupport : ∀ᶠ L : ℝ in atTop, ∀ d : Fin ((j+k)+(l+m)) → ℕ,
      ⌈Real.exp (σ*L)⌉₊ < (∏ i, d i) →
        Fc (WithLp.toLp 2 (fun i => Real.log (d i)/L)) = 0 := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    apply simplex_support_implies_product_cutoff Fc σ L ⌈Real.exp (σ*L)⌉₊ hL (Nat.le_ceil _)
    intro x hx hsum
    change ((F x : ℝ) : ℂ) = 0
    exact_mod_cast hFs x hx (lt_of_le_of_lt hbudget hsum)
  have hdiv : ∀ᶠ L : ℝ in atTop, ∀ d : Fin ((j+k)+(l+m)) → ℕ,
      (Fr (WithLp.toLp 2 (fun i => Real.log (d i)/L)) : ℂ) =
        Fc (WithLp.toLp 2 (fun i => Real.log (d i)/L)) := Filter.Eventually.of_forall (fun L d => rfl)
  refine ⟨A,?_⟩
  intro b h D hb hshifts
  have hc := smooth_conditioned_counting_density_relative_divisor_match σ σ₁ θ τ hσ hσσ hστ
    hτ hτθ hθ ((j+k)+(l+m)) b h D Fr Fc A hrep hFr.continuous hFrc hFcc hFcs hdiv hb hSupport hshifts
  intro ε hε
  filter_upwards [hc ε hε,eventually_gt_atTop (0:ℝ)] with L hL hLpos
  have htest (d : Fin ((j+k)+(l+m)) → ℕ) :
      Fr (WithLp.toLp 2 (fun i => Real.log (d i)/L)) =
        correlationPairTest
          (correlationPairTest (truncatedCumulativeSimplexTest M w χ L j) (truncatedCumulativeSimplexTest M w χ L k))
          (correlationPairTest (truncatedCumulativeSimplexTest M w χ L l) (truncatedCumulativeSimplexTest M w χ L m)) d :=
    hFm L hLpos d
  dsimp only at hL ⊢
  simp only [htest] at hL
  exact hL

#print axioms four_block_integer_count_all_families
end GoldbachEvenClasses
