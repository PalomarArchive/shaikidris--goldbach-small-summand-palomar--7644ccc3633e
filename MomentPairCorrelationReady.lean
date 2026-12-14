module
public import MomentPairWeightBridge
@[expose] public section
namespace PrimeShifts
open MeasureTheory
open scoped SchwartzMap ContDiff

/-- The constructed paired compact extension and its actual damped Fourier
weight satisfy both left and right singleton-face cancellations. -/
theorem constructedPairedTest_correlation_weight_faces {j k : ℕ}
    (f : (Fin j → ℝ) → ℝ) (g : (Fin k → ℝ) → ℝ)
    (F1 : (Fin j → ℝ) → ℝ) (F2 : (Fin k → ℝ) → ℝ)
    (hF1 : ContDiff ℝ ∞ F1) (hF1c : HasCompactSupport F1)
    (hF2 : ContDiff ℝ ∞ F2) (hF2c : HasCompactSupport F2)
    (hmatch1 : ∀ v, (∀ q, 0 ≤ v q) → F1 v = ∫ u, if ∀ q, v q ≤ u q then f u else 0)
    (hmatch2 : ∀ v, (∀ q, 0 ≤ v q) → F2 v = ∫ u, if ∀ q, v q ≤ u q then g u else 0) :
    ∃ (F : EuclideanSpace ℝ (Fin (j+k)) → ℂ) (W : 𝓢((Fin (j+k) → ℝ), ℂ)),
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ v : Fin (j+k) → ℝ, (∀ q, 0 ≤ v q) → F (WithLp.toLp 2 v) =
        ((∫ u : Fin j → ℝ, if ∀ q, v (Fin.castAdd k q) ≤ u q then f u else 0) : ℂ) *
        ((∫ u : Fin k → ℝ, if ∀ q, v (Fin.natAdd j q) ≤ u q then g u else 0) : ℂ)) ∧
      (∀ x : Fin (j+k) → ℝ,
        F (WithLp.toLp 2 x) = ∫ y : Fin (j+k) → ℝ,
          Complex.exp ((-(∑ i, (x i : ℂ))) -
            ((inner ℝ (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (j+k)))
              (WithLp.toLp 2 x) : ℝ) : ℂ) * Complex.I) * W y) ∧
      (∀ (v : Fin (j+k) → ℝ) (i : Fin j), (∀ q, 0 ≤ v q) → v (Fin.castAdd k i) = 0 →
        (∃ r : ℝ, 0 < r ∧ ∀ u, u i < r → f u = 0) →
        (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y (Fin.castAdd k i) : ℂ))) = 0) ∧
      (∀ (v : Fin (j+k) → ℝ) (i : Fin k), (∀ q, 0 ≤ v q) → v (Fin.natAdd j i) = 0 →
        (∃ r : ℝ, 0 < r ∧ ∀ u, u i < r → g u = 0) →
        (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y (Fin.natAdd j i) : ℂ))) = 0) := by
  obtain ⟨F,hF,hFc,hmatch⟩ := exists_paired_orthant_extension f g F1 F2 hF1 hF1c hF2 hF2c hmatch1 hmatch2
  obtain ⟨W,hrep⟩ := compact_test_damped_fourier F hFc hF
  have hfaces := pairedTest_correlation_weight_faces F hF W hrep f g hmatch
  exact ⟨F,W,hF,hFc,hmatch,hrep,hfaces.1,hfaces.2⟩

#print axioms constructedPairedTest_correlation_weight_faces
end PrimeShifts
