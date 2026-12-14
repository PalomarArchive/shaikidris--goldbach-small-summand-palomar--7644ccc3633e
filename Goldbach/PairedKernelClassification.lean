module
public import Goldbach.PairedKernelSquare
public import MomentSubsetOffDiagonal
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory Set PrimeShifts
open scoped Topology SchwartzMap ContDiff

/-- The same paired-test weight gives the square coefficient on equal ordered
subsets and zero on unequal ordered subsets. -/
theorem paired_kernel_ordered_subset_classification (M j : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ)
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
          lightTruncatedSimplexIntegrand M j w χ u else 0) : ℂ))
    (hl : ∀ (v : Fin (j+j) → ℝ) (i : Fin j), (∀ q, 0 ≤ v q) → v (Fin.castAdd j i) = 0 →
      (∫ y, (coordinateModulation v y * A y) * (1 + Complex.I * (y (Fin.castAdd j i) : ℂ))) = 0)
    (hright : ∀ (v : Fin (j+j) → ℝ) (i : Fin j), (∀ q, 0 ≤ v q) → v (Fin.natAdd j i) = 0 →
      (∫ y, (coordinateModulation v y * A y) * (1 + Complex.I * (y (Fin.natAdd j i) : ℂ))) = 0) :
    ∀ (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = j),
      (∫ y, A y * repeatedCoordinateKernel
        (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) y) =
      if S = T then
        ((∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
          (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ) : ℂ)
      else 0 := by
  classical
  intro S T hs ht
  by_cases he : S = T
  · subst T
    have hdiag := paired_kernel_square_of_orthant M j w χ ρ r hw hwcompact hχ hcut hvanish F A hF hrep horth
      (S.orderEmbOfFin hs) (S.orderEmbOfFin hs).injective
    simpa only [if_true] using hdiag
  · simpa only [he, if_false] using ordered_subsets_kernel_zero A S T hs ht he hl hright

#print axioms paired_kernel_ordered_subset_classification
end GoldbachEvenClasses
