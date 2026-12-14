module
public import MomentMarkedTensor
public import MomentMixedOrthantTest
public import MomentTranslationPositive
@[expose] public section
namespace PrimeShifts
open MeasureTheory Set Finset Filter
open scoped Topology ContDiff SchwartzMap

/-- The density produced by differentiating the marked deleted test. -/
noncomputable def markedDeletedDensity {j : ℕ} (G : ℝ → ℝ)
    (f : (Fin j → ℝ) → ℝ) (g : (Fin (j+1) → ℝ) → ℝ)
    (v : Fin ((1+1)+(j+j)) → ℝ) : ℂ :=
  ((-deriv G (v (Fin.castAdd (j+j) (0 : Fin (1+1)))) *
    -deriv G (v (Fin.castAdd (j+j) (1 : Fin (1+1)))) *
    ((f (fun q => v (Fin.natAdd (1+1) (Fin.castAdd j q))) +
      ∫ x in Set.Ici (0:ℝ), g (Fin.snoc (fun q => v (Fin.natAdd (1+1) (Fin.castAdd j q))) x)) *
     (f (fun q => v (Fin.natAdd (1+1) (Fin.natAdd j q))) +
      ∫ x in Set.Ici (0:ℝ), g (Fin.snoc (fun q => v (Fin.natAdd (1+1) (Fin.natAdd j q))) x))) : ℝ) : ℂ)

/-- The same Fourier weight used for the actual mixed test has vanishing
off-diagonal terms and a diagonal equal to the translated marked density. -/
theorem mixed_actual_weight_diagonal_density (M j : ℕ)
    (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0) :
    ∃ (F : EuclideanSpace ℝ (Fin ((1+1)+(j+j))) → ℂ)
      (W : 𝓢((Fin ((1+1)+(j+j)) → ℝ), ℂ)),
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ CorrelationDampedRep F W ∧
      (∀ t : Fin ((1+1)+(j+j)) → ℝ, (∀ i, 0 ≤ t i) → (ρ+ρ)+(ρ+ρ) < ∑ i, t i → F (WithLp.toLp 2 t) = 0) ∧
      (∀ (L : ℝ), 0 < L → ∀ d : Fin ((1+1)+(j+j)) → ℕ,
        F (WithLp.toLp 2 (fun i => Real.log (d i) / L)) =
          ((correlationPairTest
            (correlationPairTest (fun d => G (Real.log (d 0) / L)) (fun d => G (Real.log (d 0) / L)))
            (correlationPairTest
              (fun d => truncatedCumulativeSimplexTest M w χ L j d + truncatedCumulativeSimplexTest M w χ L (j+1) (Fin.snoc d 1))
              (fun d => truncatedCumulativeSimplexTest M w χ L j d + truncatedCumulativeSimplexTest M w χ L (j+1) (Fin.snoc d 1))) d : ℝ) : ℂ)) ∧
      (∀ (a : ℤ) (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = j),
        a ∉ S → a ∉ T → S ≠ T →
        (∫ y, W y * repeatedCoordinateKernel
          (Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht))) y) = 0) ∧
      (∀ (a : ℤ) (f : Fin j → ℤ), Function.Injective f → (∀ i, f i ≠ a) →
        (∫ y, W y * repeatedCoordinateKernel (Fin.append (fun _ : Fin (1+1) => a) (Fin.append f f)) y) =
          pairTranslationChain (markedDeletedDensity G (lightTruncatedSimplexIntegrand M j w χ)
            (lightTruncatedSimplexIntegrand M (j+1) w χ)) (markedDiagonalPairList j) (fun _ => 0)) := by
  obtain ⟨F,W,hF,hFc,hrep,hFs,horth,hmatch,hl,hright⟩ :=
    exists_mixed_common_weight_orthant M j j w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs
  obtain ⟨hf,hfc,_,_⟩ := lightTruncatedSimplex_properties M j w χ ρ r hw hwcompact hχ hcut hvanish
  obtain ⟨hg,hgc,_,_⟩ := lightTruncatedSimplex_properties M (j+1) w χ ρ r hw hwcompact hχ hcut hvanish
  let F' : (Fin ((1+1)+(j+j)) → ℝ) → ℂ := fun v => F (WithLp.toLp 2 v)
  have hF' : ContDiff ℝ ∞ F' := hF.comp PiLp.contDiff_toLp
  have hrep' : fourierPhaseEval W = physicalDamp F' := by
    funext v
    exact (damped_representation_to_unit F W hrep v).symm
  refine ⟨F,W,hF,hFc,hrep,hFs,hmatch,?_,?_⟩
  · intro a S T hs ht haS haT hne
    exact marked_unequal_subsets_kernel_zero W a S T hs ht haS haT hne hl hright
  · intro a f hinj ha
    rw [marked_diagonal_kernel_eq_translations F W hF hrep a f hinj ha]
    apply pairTranslationChain_congr_positive
    · intro u hu
      simpa only [markedDeletedDensity] using
        marked_deleted_pair_derivative G _ _ hG hGc hf.continuous hfc hg.continuous hgc F' W hF' hrep'
          (fun z hz => horth z (fun q => (hz q).le)) u hu
    · intro q
      exact le_rfl
    · intro q
      exact Or.inr (markedDiagonalPairList_covers j q)

#print axioms mixed_actual_weight_diagonal_density
end PrimeShifts
