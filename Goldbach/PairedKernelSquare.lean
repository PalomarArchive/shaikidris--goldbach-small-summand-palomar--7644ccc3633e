module
public import MomentConditionedDiagonal
public import MomentCanonicalTestDefs
public import CorrelationGivenWeight
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory Set PrimeShifts
open scoped Topology SchwartzMap ContDiff

/-- Any smooth damped test with the canonical paired orthant identity has the
same diagonal Fourier coefficient: the positive-orthant square integral. -/
theorem paired_kernel_square_of_orthant (M j : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (F : EuclideanSpace ℝ (Fin (j+j)) → ℂ)
    (A : 𝓢((Fin (j+j) → ℝ), ℂ)) (hF : ContDiff ℝ ∞ F)
    (hrep : CorrelationDampedRep F A)
    (horth : ∀ v : Fin (j+j) → ℝ, (∀ q, 0 ≤ v q) → F (WithLp.toLp 2 v) =
        ((∫ u : Fin j → ℝ, if ∀ q, v (Fin.castAdd j q) ≤ u q then
          lightTruncatedSimplexIntegrand M j w χ u else 0) : ℂ) *
        ((∫ u : Fin j → ℝ, if ∀ q, v (Fin.natAdd j q) ≤ u q then
          lightTruncatedSimplexIntegrand M j w χ u else 0) : ℂ)) :
    ∀ h : Fin j → ℤ, Function.Injective h →
      (∫ y, A y * repeatedCoordinateKernel (Fin.append h h) y) =
        ((∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
          (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ) : ℂ) := by
  let F' : (Fin (j+j) → ℝ) → ℂ := fun v => F (WithLp.toLp 2 v)
  have hF' : ContDiff ℝ ∞ F' := hF.comp PiLp.contDiff_toLp
  have hrep' : fourierPhaseEval A = physicalDamp F' := by
    funext v
    exact (damped_representation_to_unit F A hrep v).symm
  have hm' : ∀ v : Fin (j+j) → ℝ, (∀ q, 0 ≤ v q) → F' v =
      ((orthantCumulative (lightTruncatedSimplexIntegrand M j w χ) (fun q => v (Fin.castAdd j q)) *
        orthantCumulative (lightTruncatedSimplexIntegrand M j w χ) (fun q => v (Fin.natAdd j q)) : ℝ) : ℂ) := by
    intro v hv
    simpa only [orthantCumulative, ← integral_complex_ofReal, apply_ite,
      Complex.ofReal_zero, Complex.ofReal_mul] using horth v hv
  intro h hh
  rw [diagonal_kernel_eq_physical_of_smooth F A hF hrep h hh]
  change physicalPairOperators F' (diagonalPairList j) (fun _ => 0) = _
  rw [physicalPairOperators_separate F' A hF' hrep']
  rw [canonical_diagonal_translations_integrand M w χ ρ r hw hwcompact hχ hcut hvanish F' A hF' hrep' hm']
  exact canonical_diagonal_translations_square M j w χ ρ r hw hwcompact hχ hcut hvanish

#print axioms paired_kernel_square_of_orthant
end GoldbachEvenClasses
