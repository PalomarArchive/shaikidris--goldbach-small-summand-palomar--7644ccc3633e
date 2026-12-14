module
public import MomentPairFace
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory
open scoped SchwartzMap ContDiff

/-- The manuscript's simplex integrand vanishes whenever any coordinate
lies below the one-dimensional support threshold. -/
theorem simplex_product_support_below {j : ℕ} (w χ : ℝ → ℝ) (r : ℝ)
    (hw : ∀ x, x < r → w x = 0) (i : Fin j) (u : Fin j → ℝ) (hu : u i < r) :
    (-1:ℝ)^j * χ (∑ q, u q) * ∏ q, w (u q) = 0 := by
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (hw _ hu), mul_zero]

/-- The left singleton-face cancellation for the paper's product-form
simplex integrand; only the compact extension matching condition remains. -/
theorem pairedSimplex_left_singleton_zero {j k : ℕ}
    (F : EuclideanSpace ℝ (Fin (j+k)) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F)
    (w χ : ℝ → ℝ) (r : ℝ) (hr : 0 < r) (hw : ∀ x, x < r → w x = 0)
    (H : (Fin k → ℝ) → ℂ)
    (hmatch : ∀ v : Fin (j+k) → ℝ, (∀ q, 0 ≤ v q) →
      F (WithLp.toLp 2 v) =
        ((∫ u : Fin j → ℝ, if ∀ q, v (Fin.castAdd k q) ≤ u q then
          (-1:ℝ)^j * χ (∑ q, u q) * ∏ q, w (u q) else 0) : ℂ) *
          H (fun q => v (Fin.natAdd j q))) :
    ∃ W : 𝓢((Fin (j+k) → ℝ), ℂ), ∀ (v : Fin (j+k) → ℝ) (i : Fin j),
      (∀ q, 0 ≤ v q) → v (Fin.castAdd k i) = 0 →
      (∫ y, (coordinateModulation v y * W y) *
        (1 + Complex.I * (y (Fin.castAdd k i) : ℂ))) = 0 := by
  obtain ⟨W,hW⟩ := pairedTest_left_singleton_zero F hcompact hsmooth
    (fun u : Fin j → ℝ => (-1:ℝ)^j * χ (∑ q, u q) * ∏ q, w (u q)) H (by
      intro v hv
      have hh := hmatch v hv
      push_cast at hh ⊢
      exact hh)
  refine ⟨W, ?_⟩
  intro v i hv hvi
  apply hW v i hv hvi
  exact ⟨r,hr,fun u hu => simplex_product_support_below w χ r hw i u hu⟩

/-- The symmetric right singleton-face cancellation. -/
theorem pairedSimplex_right_singleton_zero {j k : ℕ}
    (F : EuclideanSpace ℝ (Fin (j+k)) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F)
    (w χ : ℝ → ℝ) (r : ℝ) (hr : 0 < r) (hw : ∀ x, x < r → w x = 0)
    (H : (Fin j → ℝ) → ℂ)
    (hmatch : ∀ v : Fin (j+k) → ℝ, (∀ q, 0 ≤ v q) →
      F (WithLp.toLp 2 v) = H (fun q => v (Fin.castAdd k q)) *
        ((∫ u : Fin k → ℝ, if ∀ q, v (Fin.natAdd j q) ≤ u q then
          (-1:ℝ)^k * χ (∑ q, u q) * ∏ q, w (u q) else 0) : ℂ)) :
    ∃ W : 𝓢((Fin (j+k) → ℝ), ℂ), ∀ (v : Fin (j+k) → ℝ) (i : Fin k),
      (∀ q, 0 ≤ v q) → v (Fin.natAdd j i) = 0 →
      (∫ y, (coordinateModulation v y * W y) *
        (1 + Complex.I * (y (Fin.natAdd j i) : ℂ))) = 0 := by
  obtain ⟨W,hW⟩ := pairedTest_right_singleton_zero F hcompact hsmooth
    (fun u : Fin k → ℝ => (-1:ℝ)^k * χ (∑ q, u q) * ∏ q, w (u q)) H (by
      intro v hv
      have hh := hmatch v hv
      push_cast at hh ⊢
      exact hh)
  refine ⟨W, ?_⟩
  intro v i hv hvi
  apply hW v i hv hvi
  exact ⟨r,hr,fun u hu => simplex_product_support_below w χ r hw i u hu⟩

#print axioms simplex_product_support_below
#print axioms pairedSimplex_left_singleton_zero
#print axioms pairedSimplex_right_singleton_zero
end PrimeShifts
