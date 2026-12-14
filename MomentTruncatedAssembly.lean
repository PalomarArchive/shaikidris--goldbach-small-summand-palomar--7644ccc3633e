module
public import MomentTruncatedPaired
@[expose] public section
namespace PrimeShifts
open MeasureTheory
open scoped ContDiff SchwartzMap

/-- The paired test construction is connected to the canonical divisor weights,
with its support bound, damped Fourier representation and face cancellations
all witnessed by the same compact test and frequency weight. -/
theorem canonicalTruncated_paired_correlation_faces (M j k : ℕ)
    (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hvanish : ∀ x, x < r → w x = 0) :
    ∃ (F : EuclideanSpace ℝ (Fin (j+k)) → ℂ) (W : 𝓢((Fin (j+k) → ℝ), ℂ)),
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ (L : ℝ), 0 < L → ∀ d : Fin (j+k) → ℕ,
        F (WithLp.toLp 2 (fun q => Real.log (d q) / L)) =
          ((truncatedCumulativeSimplexTest M w χ L j (fun q => d (Fin.castAdd k q)) : ℝ) : ℂ) *
          ((truncatedCumulativeSimplexTest M w χ L k (fun q => d (Fin.natAdd j q)) : ℝ) : ℂ)) ∧
      (∀ v : Fin (j+k) → ℝ, (∀ q, 0 ≤ v q) → ρ + ρ ≤ ∑ q, v q → F (WithLp.toLp 2 v) = 0) ∧
      (∀ x : Fin (j+k) → ℝ,
        F (WithLp.toLp 2 x) = ∫ y : Fin (j+k) → ℝ,
          Complex.exp ((-(∑ i, (x i : ℂ))) -
            ((inner ℝ (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (j+k)))
              (WithLp.toLp 2 x) : ℝ) : ℂ) * Complex.I) * W y) ∧
      (∀ (v : Fin (j+k) → ℝ) (i : Fin j), (∀ q, 0 ≤ v q) → v (Fin.castAdd k i) = 0 →
        (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y (Fin.castAdd k i) : ℂ))) = 0) ∧
      (∀ (v : Fin (j+k) → ℝ) (i : Fin k), (∀ q, 0 ≤ v q) → v (Fin.natAdd j i) = 0 →
        (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y (Fin.natAdd j i) : ℂ))) = 0) := by
  obtain ⟨F,W,hF,hFc,hmatch,hs,hrep,hl,hright⟩ :=
    truncatedSimplex_paired_correlation_faces M j k w χ ρ r hρ hr hw hwc hχ hcut hvanish
  refine ⟨F,W,hF,hFc,?_,hs,hrep,hl,hright⟩
  intro L hL d
  exact paired_orthant_match_canonical M j k w χ F hmatch L hL d

#print axioms canonicalTruncated_paired_correlation_faces
end PrimeShifts
