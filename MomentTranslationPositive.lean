module
public import MomentDerivativeRecursion
public import MomentPairTranslationChain
public import MomentCanonicalFourierPhysical
@[expose] public section
namespace PrimeShifts
open MeasureTheory Set Finset
open scoped Topology ContDiff SchwartzMap

/-- If every coordinate is already positive or will be touched by the
remaining pair list, the final translation points are positive. -/
theorem pairTranslationChain_congr_positive {m : ℕ}
    (F G : (Fin m → ℝ) → ℂ)
    (h : ∀ u, (∀ q, 0 < u q) → F u = G u)
    (ps : List (Fin m × Fin m)) (v : Fin m → ℝ)
    (hv : ∀ q, 0 ≤ v q)
    (hcover : ∀ q, 0 < v q ∨ ∃ p ∈ ps, q = p.1 ∨ q = p.2) :
    pairTranslationChain F ps v = pairTranslationChain G ps v := by
  induction ps generalizing v with
  | nil =>
    apply h
    intro q
    simpa using hcover q
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    simp only [pairTranslationChain]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxp : 0 < x := hx
    let z : Fin m → ℝ := fun q => v q + (if q = a then x else 0) + (if q = b then x else 0)
    have hz : ∀ q, 0 ≤ z q := by
      intro q
      dsimp [z]
      split_ifs <;> linarith [hv q,hxp]
    have hc : ∀ q, 0 < z q ∨ ∃ p ∈ ps, q = p.1 ∨ q = p.2 := by
      intro q
      rcases hcover q with hpos | ⟨p,hp,hq⟩
      · left
        dsimp [z]
        split_ifs <;> linarith [hpos,hxp]
      · simp only [List.mem_cons] at hp
        rcases hp with hp | hp
        · subst p
          left
          rcases hq with hq | hq
          · subst q
            simp only [z, ite_true]
            split_ifs <;> linarith [hv a,hxp]
          · subst q
            simp only [z, ite_true]
            split_ifs <;> linarith [hv b,hxp]
        · exact Or.inr ⟨p,hp,hq⟩
    exact ih z hz hc

/-- The canonical diagonal pair list touches every coordinate. -/
theorem diagonalPairList_covers (j : ℕ) (q : Fin (j+j)) :
    ∃ p ∈ diagonalPairList j, q = p.1 ∨ q = p.2 := by
  have hp := diagonal_pairs_perm_univ j
  have hm : q ∈ (diagonalPairList j).flatMap (fun p => [p.1,p.2]) := by
    apply hp.mem_iff.mpr
    simp
  obtain ⟨p,hp,hq⟩ := List.mem_flatMap.mp hm
  refine ⟨p,hp,?_⟩
  simpa using hq

/-- The whole diagonal translation chain can use the product of the actual
canonical integrands in place of derivatives of the compact extension. -/
theorem canonical_diagonal_translations_integrand {j : ℕ} (M : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (F : (Fin (j+j) → ℝ) → ℂ) (W : 𝓢((Fin (j+j) → ℝ), ℂ))
    (hF : ContDiff ℝ ∞ F) (hrep : fourierPhaseEval W = physicalDamp F)
    (hmatch : ∀ v : Fin (j+j) → ℝ, (∀ q, 0 ≤ v q) → F v =
      ((orthantCumulative (lightTruncatedSimplexIntegrand M j w χ) (fun q => v (Fin.castAdd j q)) *
        orthantCumulative (lightTruncatedSimplexIntegrand M j w χ) (fun q => v (Fin.natAdd j q)) : ℝ) : ℂ)) :
    pairTranslationChain (pairDerivativeChain F (diagonalPairList j)) (diagonalPairList j) (fun _ => 0) =
      pairTranslationChain (fun v : Fin (j+j) → ℝ =>
        (lightTruncatedSimplexIntegrand M j w χ (fun q => v (Fin.castAdd j q)) : ℂ) *
        (lightTruncatedSimplexIntegrand M j w χ (fun q => v (Fin.natAdd j q)) : ℂ))
          (diagonalPairList j) (fun _ => 0) := by
  apply pairTranslationChain_congr_positive
  · intro u hu
    exact canonical_diagonal_full_derivative M w χ ρ r hw hwcompact hχ hcut hvanish F W hF hrep hmatch u hu
  · intro q
    exact le_rfl
  · intro q
    exact Or.inr (diagonalPairList_covers j q)

/-- The canonical diagonal Fourier coefficient is the full nested translation
chain applied directly to the product of the canonical integrands. -/
theorem canonical_diagonal_fourier_translations (M j : ℕ) (w χ : ℝ → ℝ)
    (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) (h : Fin j → ℤ) (hh : Function.Injective h) :
    ∃ W : 𝓢((Fin (j+j) → ℝ), ℂ),
      (∫ y, W y * repeatedCoordinateKernel (Fin.append h h) y) =
        pairTranslationChain (fun v : Fin (j+j) → ℝ =>
          (lightTruncatedSimplexIntegrand M j w χ (fun q => v (Fin.castAdd j q)) : ℂ) *
          (lightTruncatedSimplexIntegrand M j w χ (fun q => v (Fin.natAdd j q)) : ℂ))
            (diagonalPairList j) (fun _ => 0) := by
  obtain ⟨F,W,hF,hFc,hmatch,hrep,hphysical⟩ :=
    canonical_diagonal_fourier_physical M j w χ ρ r hρ hr hw hwcompact hχ hcut hvanish h hh
  let F' : (Fin (j+j) → ℝ) → ℂ := fun v => F (WithLp.toLp 2 v)
  have hs : ContDiff ℝ ∞ F' := hF.comp PiLp.contDiff_toLp
  have hr' : fourierPhaseEval W = physicalDamp F' := by
    funext v
    exact (damped_representation_to_unit F W hrep v).symm
  have hm : ∀ v : Fin (j+j) → ℝ, (∀ q, 0 ≤ v q) → F' v =
      ((orthantCumulative (lightTruncatedSimplexIntegrand M j w χ) (fun q => v (Fin.castAdd j q)) *
        orthantCumulative (lightTruncatedSimplexIntegrand M j w χ) (fun q => v (Fin.natAdd j q)) : ℝ) : ℂ) := by
    intro v hv
    simpa only [Complex.ofReal_mul] using hmatch v hv
  refine ⟨W,?_⟩
  rw [diagonal_kernel_eq_physical_of_smooth F W hF hrep h hh]
  change physicalPairOperators F' (diagonalPairList j) (fun _ => 0) = _
  rw [physicalPairOperators_separate F' W hs hr']
  exact canonical_diagonal_translations_integrand M w χ ρ r hw hwcompact hχ hcut hvanish F' W hs hr' hm

#print axioms canonical_diagonal_fourier_translations
#print axioms pairTranslationChain_congr_positive
#print axioms canonical_diagonal_translations_integrand
end PrimeShifts
