module
public import MomentDampedShared
public import MomentPairCommon
@[expose] public section
namespace PrimeShifts
open MeasureTheory Filter
open scoped SchwartzMap Topology ContDiff

/-- A flat face cancels with the specific weight supplied by the correlation
formula, rather than with an independently selected weight. -/
theorem compactTest_given_weight_flat_zero {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ) (hsmooth : ContDiff ℝ ∞ F)
    (W : 𝓢((Fin m → ℝ), ℂ))
    (hrep : ∀ x : Fin m → ℝ,
      F (WithLp.toLp 2 x) = ∫ y : Fin m → ℝ,
        Complex.exp ((-(∑ i, (x i : ℂ))) -
          ((inner ℝ (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin m))
            (WithLp.toLp 2 x) : ℝ) : ℂ) * Complex.I) * W y)
    (v : Fin m → ℝ) (i : Fin m)
    (hflat : ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 ≤ t → t < r →
      F (WithLp.toLp 2 (fun q => v q + if q = i then t else 0)) = F (WithLp.toLp 2 v)) :
    (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ))) = 0 := by
  obtain ⟨r,hr,hflat⟩ := hflat
  let line : ℝ → ℂ := fun t => F (WithLp.toLp 2 (fun q => v q + if q = i then t else 0))
  have heq : line =ᶠ[𝓝[Set.Ici (0:ℝ)] 0] (fun _ => F (WithLp.toLp 2 v)) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with t ht htr
    exact hflat t ht htr
  have hdc : HasDerivWithinAt line 0 (Set.Ici 0) 0 := by
    apply (hasDerivAt_const (0:ℝ) (F (WithLp.toLp 2 v))).hasDerivWithinAt.congr_of_eventuallyEq_of_mem heq
    exact Set.self_mem_Ici
  have hd : deriv line 0 = 0 := hdc.deriv_eq_zero (uniqueDiffWithinAt_Ici 0)
  have hh := compactTest_given_weight_singleton F hsmooth W hrep v i
  change (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ))) =
    -(Complex.exp (∑ q, (v q : ℂ)) * deriv line 0) at hh
  simpa [hd] using hh

/-- Both sides of a paired test use the very weight from its damped Fourier
representation. -/
theorem pairedTest_correlation_weight_faces {j k : ℕ}
    (F : EuclideanSpace ℝ (Fin (j+k)) → ℂ) (hsmooth : ContDiff ℝ ∞ F)
    (W : 𝓢((Fin (j+k) → ℝ), ℂ))
    (hrep : ∀ x : Fin (j+k) → ℝ,
      F (WithLp.toLp 2 x) = ∫ y : Fin (j+k) → ℝ,
        Complex.exp ((-(∑ i, (x i : ℂ))) -
          ((inner ℝ (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (j+k)))
            (WithLp.toLp 2 x) : ℝ) : ℂ) * Complex.I) * W y)
    (f : (Fin j → ℝ) → ℝ) (g : (Fin k → ℝ) → ℝ)
    (hmatch : ∀ v : Fin (j+k) → ℝ, (∀ q, 0 ≤ v q) →
      F (WithLp.toLp 2 v) =
        ((∫ u : Fin j → ℝ, if ∀ q, v (Fin.castAdd k q) ≤ u q then f u else 0) : ℂ) *
        ((∫ u : Fin k → ℝ, if ∀ q, v (Fin.natAdd j q) ≤ u q then g u else 0) : ℂ)) :
    (∀ (v : Fin (j+k) → ℝ) (i : Fin j), (∀ q, 0 ≤ v q) → v (Fin.castAdd k i) = 0 →
      (∃ r : ℝ, 0 < r ∧ ∀ u, u i < r → f u = 0) →
      (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y (Fin.castAdd k i) : ℂ))) = 0) ∧
    (∀ (v : Fin (j+k) → ℝ) (i : Fin k), (∀ q, 0 ≤ v q) → v (Fin.natAdd j i) = 0 →
      (∃ r : ℝ, 0 < r ∧ ∀ u, u i < r → g u = 0) →
      (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y (Fin.natAdd j i) : ℂ))) = 0) := by
  constructor
  · intro v i hv hvi hsupport
    apply compactTest_given_weight_flat_zero F hsmooth W hrep v (Fin.castAdd k i)
    exact pairedTest_left_face_flat F f
      (fun z => ((∫ u : Fin k → ℝ, if ∀ q, z q ≤ u q then g u else 0) : ℂ)) hmatch
      v i hv hvi hsupport
  · intro v i hv hvi hsupport
    apply compactTest_given_weight_flat_zero F hsmooth W hrep v (Fin.natAdd j i)
    exact pairedTest_right_face_flat F g
      (fun z => ((∫ u : Fin j → ℝ, if ∀ q, z q ≤ u q then f u else 0) : ℂ)) hmatch
      v i hv hvi hsupport

#print axioms compactTest_given_weight_flat_zero
#print axioms pairedTest_correlation_weight_faces
end PrimeShifts
