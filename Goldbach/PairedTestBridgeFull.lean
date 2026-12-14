module
public import MomentTruncatedPaired
public import MomentCanonicalTestDefs
public import CorrelationGivenWeight
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory PrimeShifts
open scoped Topology SchwartzMap ContDiff

/-- A single smooth test and damped Fourier weight supply the actual paired
divisor test, simplex support, and both singleton face cancellations. -/
theorem paired_integer_test_bridge_full (M j k : ℕ)
    (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hvanish : ∀ x, x < r → w x = 0) :
    ∃ (F : EuclideanSpace ℝ (Fin (j+k)) → ℝ)
      (Fc : EuclideanSpace ℝ (Fin (j+k)) → ℂ)
      (A : 𝓢((Fin (j+k) → ℝ), ℂ)),
      Continuous F ∧ HasCompactSupport F ∧ ContDiff ℝ ∞ Fc ∧ HasCompactSupport Fc ∧
      CorrelationDampedRep Fc A ∧
      (∀ v : Fin (j+k) → ℝ, (∀ q, 0 ≤ v q) → Fc (WithLp.toLp 2 v) =
        ((∫ u : Fin j → ℝ, if ∀ q, v (Fin.castAdd k q) ≤ u q then
          lightTruncatedSimplexIntegrand M j w χ u else 0) : ℂ) *
        ((∫ u : Fin k → ℝ, if ∀ q, v (Fin.natAdd j q) ≤ u q then
          lightTruncatedSimplexIntegrand M k w χ u else 0) : ℂ)) ∧
      (∀ x : Fin (j+k) → ℝ, (∀ i, 0 ≤ x i) → ρ+ρ < ∑ i, x i → Fc (WithLp.toLp 2 x) = 0) ∧
      (∀ (L : ℝ), 0 < L → ∀ d : Fin (j+k) → ℕ,
        F (WithLp.toLp 2 (fun i => Real.log (d i)/L)) =
          truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd k i)) *
          truncatedCumulativeSimplexTest M w χ L k (fun i => d (Fin.natAdd j i)) ∧
        (F (WithLp.toLp 2 (fun i => Real.log (d i)/L)) : ℂ) =
          Fc (WithLp.toLp 2 (fun i => Real.log (d i)/L))) ∧
      (∀ (v : Fin (j+k) → ℝ) (i : Fin j), (∀ q, 0 ≤ v q) → v (Fin.castAdd k i) = 0 →
        (∫ y, (coordinateModulation v y * A y) * (1 + Complex.I * (y (Fin.castAdd k i) : ℂ))) = 0) ∧
      (∀ (v : Fin (j+k) → ℝ) (i : Fin k), (∀ q, 0 ≤ v q) → v (Fin.natAdd j i) = 0 →
        (∫ y, (coordinateModulation v y * A y) * (1 + Complex.I * (y (Fin.natAdd j i) : ℂ))) = 0) := by
  obtain ⟨Fc,A,hFc,hFcc,horth,hsupport,hrep,hl,hright⟩ :=
    truncatedSimplex_paired_correlation_faces M j k w χ ρ r hρ hr hw hwc hχ hcut hvanish
  let F : EuclideanSpace ℝ (Fin (j+k)) → ℝ := fun x => (Fc x).re
  have hcont : Continuous F := Complex.continuous_re.comp hFc.continuous
  have hc : HasCompactSupport F := by
    change HasCompactSupport ((fun z : ℂ => z.re) ∘ Fc)
    exact hFcc.comp_left rfl
  refine ⟨F,Fc,A,hcont,hc,hFc,hFcc,hrep,horth,?_,?_,hl,hright⟩
  · intro x hx hs
    exact hsupport x hx (le_of_lt hs)
  · intro L hL d
    have hm := paired_orthant_match_canonical M j k w χ Fc horth L hL d
    have hre := congrArg Complex.re hm
    have hre' : F (WithLp.toLp 2 (fun i => Real.log (d i)/L)) =
        truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd k i)) *
          truncatedCumulativeSimplexTest M w χ L k (fun i => d (Fin.natAdd j i)) := by
      simpa [F] using hre
    refine ⟨hre', ?_⟩
    rw [hre', hm]
    push_cast
    rfl

#print axioms paired_integer_test_bridge_full
end GoldbachEvenClasses
