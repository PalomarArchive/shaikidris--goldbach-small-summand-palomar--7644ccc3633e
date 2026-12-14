module
public import MomentOrthantCongruence
public import MomentPairStageSmooth
public import MomentTruncatedPaired
@[expose] public section
namespace PrimeShifts
open MeasureTheory Set Finset
open scoped Topology ContDiff SchwartzMap

/-- Every coordinate pair on the diagonal uses one left and one right index. -/
theorem diagonalPairList_distinct (j : ℕ) :
    ∀ p ∈ diagonalPairList j, p.1 ≠ p.2 := by
  intro p hp
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hp
  subst p
  simp only
  intro heq
  have hv := congrArg Fin.val heq
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

/-- The Fourier coefficient of the canonical diagonal test equals the full
pair-operator chain applied directly to the actual cumulative simplex test.
The compact extension and Fourier weight are those of the correlation proof. -/
theorem canonical_diagonal_fourier_physical (M j : ℕ) (w χ : ℝ → ℝ)
    (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) (h : Fin j → ℤ) (hh : Function.Injective h) :
    ∃ (F : EuclideanSpace ℝ (Fin (j+j)) → ℂ) (W : 𝓢((Fin (j+j) → ℝ), ℂ)),
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ v : Fin (j+j) → ℝ, (∀ q, 0 ≤ v q) → F (WithLp.toLp 2 v) =
        ((orthantCumulative (lightTruncatedSimplexIntegrand M j w χ)
          (fun q => v (Fin.castAdd j q)) : ℝ) : ℂ) *
        ((orthantCumulative (lightTruncatedSimplexIntegrand M j w χ)
          (fun q => v (Fin.natAdd j q)) : ℝ) : ℂ)) ∧
      (∀ x : Fin (j+j) → ℝ, F (WithLp.toLp 2 x) = ∫ y : Fin (j+j) → ℝ,
        Complex.exp ((-(∑ i, (x i : ℂ))) -
          ((inner ℝ (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (j+j)))
            (WithLp.toLp 2 x) : ℝ) : ℂ) * Complex.I) * W y) ∧
      (∫ y, W y * repeatedCoordinateKernel (Fin.append h h) y) =
        physicalPairOperators (fun v : Fin (j+j) → ℝ =>
          ((orthantCumulative (lightTruncatedSimplexIntegrand M j w χ)
            (fun q => v (Fin.castAdd j q)) : ℝ) : ℂ) *
          ((orthantCumulative (lightTruncatedSimplexIntegrand M j w χ)
            (fun q => v (Fin.natAdd j q)) : ℝ) : ℂ)) (diagonalPairList j) (fun _ => 0) := by
  classical
  obtain ⟨F,W,hF,hFc,hmatch,hs,hrep,_,_⟩ :=
    truncatedSimplex_paired_correlation_faces M j j w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  have hm : ∀ v : Fin (j+j) → ℝ, (∀ q, 0 ≤ v q) → F (WithLp.toLp 2 v) =
        ((orthantCumulative (lightTruncatedSimplexIntegrand M j w χ)
          (fun q => v (Fin.castAdd j q)) : ℝ) : ℂ) *
        ((orthantCumulative (lightTruncatedSimplexIntegrand M j w χ)
          (fun q => v (Fin.natAdd j q)) : ℝ) : ℂ) := by
    intro v hv
    simpa only [orthantCumulative, ← integral_complex_ofReal, apply_ite,
      Complex.ofReal_zero] using hmatch v hv
  refine ⟨F,W,hF,hFc,hm,hrep,?_⟩
  rw [diagonal_kernel_eq_physical_of_smooth F W hF hrep h hh]
  exact physicalPairOperators_congr_nonnegative _ _ hm (diagonalPairList j)
    (diagonalPairList_distinct j) (fun _ => 0) (fun _ => le_rfl)

#print axioms diagonalPairList_distinct
#print axioms canonical_diagonal_fourier_physical
end PrimeShifts
