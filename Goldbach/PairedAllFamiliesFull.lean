module
public import Goldbach.CountingDivisorMatch
public import Goldbach.PairedTestBridgeFull
public import CorrelationSimplexSupport
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory PrimeShifts
open scoped Topology SchwartzMap ContDiff

/-- The actual conditioned integer average for the paired canonical simplex
tests has the relative Fourier-kernel asymptotic with the same weight that
provides both singleton face cancellations. -/
theorem paired_simplex_conditioned_integer_count_all_families_full (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M j k : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hvanish : ∀ x, x < r → w x = 0)
    (hbudget : ρ+ρ ≤ σ)
 :
    ∃ A : 𝓢((Fin (j+k) → ℝ), ℂ),
      (∀ (v : Fin (j+k) → ℝ) (i : Fin j), (∀ q, 0 ≤ v q) → v (Fin.castAdd k i) = 0 →
        (∫ y, (coordinateModulation v y * A y) * (1 + Complex.I * (y (Fin.castAdd k i) : ℂ))) = 0) ∧
      (∀ (v : Fin (j+k) → ℝ) (i : Fin k), (∀ q, 0 ≤ v q) → v (Fin.natAdd j i) = 0 →
        (∫ y, (coordinateModulation v y * A y) * (1 + Complex.I * (y (Fin.natAdd j i) : ℂ))) = 0) ∧
      ∃ Fc : EuclideanSpace ℝ (Fin (j+k)) → ℂ,
      ContDiff ℝ ∞ Fc ∧ CorrelationDampedRep Fc A ∧
      (∀ v : Fin (j+k) → ℝ, (∀ q, 0 ≤ v q) → Fc (WithLp.toLp 2 v) =
        ((∫ u : Fin j → ℝ, if ∀ q, v (Fin.castAdd k q) ≤ u q then
          lightTruncatedSimplexIntegrand M j w χ u else 0) : ℂ) *
        ((∫ u : Fin k → ℝ, if ∀ q, v (Fin.natAdd j q) ≤ u q then
          lightTruncatedSimplexIntegrand M k w χ u else 0) : ℂ)) ∧
      ∀ (b : ℝ → ℕ) (h : ℝ → Fin (j+k) → ℤ) (D : ℝ → ℤ),
      (∀ᶠ L : ℝ in atTop, b L < primorial (smallRadiusCutoff L)) →
      (∀ᶠ L : ℝ in atTop,
        1 ≤ D L ∧ (D L : ℝ) ≤ Real.exp L ∧ (D L : ℝ) ≤ L^4 ∧
        (∀ i, h L i ≠ 0) ∧ (∀ i, |h L i| ≤ D L)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
        let W := primorial (smallRadiusCutoff L)
        let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
          (fun n => n % W = b L)
        let T := (boundedCorrelationTuples (j+k) ⌈Real.exp (σ*L)⌉₊).filter
          (fun d => ∀ i, (d i).Coprime W)
        let g := fun d : Fin (j+k) → ℕ =>
          truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd k i)) *
          truncatedCumulativeSimplexTest M w χ L k (fun i => d (Fin.natAdd j i))
        let B : ℂ := ((W : ℂ) / (Nat.totient W : ℂ)) ^ (shiftValues (h L)).card
        let scale : ℂ := (L:ℂ)^(-((shiftValues (h L)).card:ℤ))
        let main : ℂ := (scale*B) * ∫ y, A y * repeatedCoordinateKernel (h L) y
        |(∑ n ∈ P, ∑ d ∈ T.filter (fun d => correlationCompatible (h L) d n),
          divisorCoefficient g d) / (P.card:ℝ) - main.re| ≤ ‖scale*B‖ * ε := by
  classical
  obtain ⟨F,Fc,A,hcont,hcompact,hcsmooth,hccompact,hrep,horth,hsimplex,hmatch,hl,hright⟩ :=
    paired_integer_test_bridge_full M j k w χ ρ r hρ hr hw hwc hχ hcut hvanish
  have hSupport : ∀ᶠ L : ℝ in atTop, ∀ d : Fin (j+k) → ℕ,
      ⌈Real.exp (σ*L)⌉₊ < (∏ i, d i) →
        Fc (WithLp.toLp 2 (fun i => Real.log (d i)/L)) = 0 := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    apply simplex_support_implies_product_cutoff Fc σ L ⌈Real.exp (σ*L)⌉₊ hL (Nat.le_ceil _)
    intro x hx hsum
    exact hsimplex x hx (lt_of_le_of_lt hbudget hsum)
  have hdiv : ∀ᶠ L : ℝ in atTop, ∀ d : Fin (j+k) → ℕ,
      (F (WithLp.toLp 2 (fun i => Real.log (d i)/L)) : ℂ) =
        Fc (WithLp.toLp 2 (fun i => Real.log (d i)/L)) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    intro d
    exact (hmatch L hL d).2
  refine ⟨A,hl,hright,Fc,hcsmooth,hrep,horth,?_⟩
  intro b h D hb hshifts
  have hc := smooth_conditioned_counting_density_relative_divisor_match σ σ₁ θ τ hσ hσσ hστ
    hτ hτθ hθ (j+k) b h D F Fc A hrep hcont hcompact hccompact hcsmooth hdiv hb hSupport hshifts
  intro ε hε
  filter_upwards [hc ε hε,eventually_gt_atTop (0:ℝ)] with L hL hLpos
  have htest (d : Fin (j+k) → ℕ) := (hmatch L hLpos d).1
  dsimp only at hL ⊢
  simp only [htest] at hL
  exact hL

#print axioms paired_simplex_conditioned_integer_count_all_families_full
end GoldbachEvenClasses
