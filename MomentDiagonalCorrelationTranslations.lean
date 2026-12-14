module
public import MomentTruncatedAssembly
public import MomentCanonicalFourierPhysical
public import MomentTranslationPositive
public import CorrelationGivenWeight
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped ContDiff SchwartzMap Topology

theorem diagonal_simplex_prime_correlation_with_translations
    (M j : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) :
    ∃ W : 𝓢((Fin (j+j) → ℝ), ℂ),
      (∀ h : Fin j → ℤ, Function.Injective h →
        (∫ y, W y * repeatedCoordinateKernel (Fin.append h h) y) =
          pairTranslationChain (fun v : Fin (j+j) → ℝ =>
            (lightTruncatedSimplexIntegrand M j w χ (fun q => v (Fin.castAdd j q)) : ℂ) *
            (lightTruncatedSimplexIntegrand M j w χ (fun q => v (Fin.natAdd j q)) : ℂ))
              (diagonalPairList j) (fun _ => 0)) ∧
      (∀ h : Fin j → ℤ, Function.Injective h →
        (∫ y, W y * repeatedCoordinateKernel (Fin.append h h) y) =
          physicalPairOperators (fun v : Fin (j+j) → ℝ =>
            ((orthantCumulative (lightTruncatedSimplexIntegrand M j w χ)
              (fun q => v (Fin.castAdd j q)) : ℝ) : ℂ) *
            ((orthantCumulative (lightTruncatedSimplexIntegrand M j w χ)
              (fun q => v (Fin.natAdd j q)) : ℝ) : ℂ)) (diagonalPairList j) (fun _ => 0)) ∧
      (∀ (v : Fin (j+j) → ℝ) (i : Fin j), (∀ q, 0 ≤ v q) → v (Fin.castAdd j i) = 0 →
        (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y (Fin.castAdd j i) : ℂ))) = 0) ∧
      (∀ (v : Fin (j+j) → ℝ) (i : Fin j), (∀ q, 0 ≤ v q) → v (Fin.natAdd j i) = 0 →
        (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y (Fin.natAdd j i) : ℂ))) = 0) ∧
      ∃ C : ℝ, ∃ b : ℕ, 0 ≤ C ∧
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin (j+j) → ℤ) (D : ℤ) (N : ℕ)
      (P : Finset ℕ) (Y B : ℝ) (E : ℕ → ℝ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      Real.exp ((ρ+ρ)*L) ≤ N → 0 < Y → 0 ≤ B →
      (∀ d ∈ boundedCorrelationTuples (j+j) N,
        |truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd j i)) *
         truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.natAdd j i))| ≤ B) →
      (∀ q, 0 ≤ E q) → (∀ p ∈ P, p.Prime ∧ N < p) →
      (∀ q ∈ squarefreeCorrelationModuli N, ∀ a < q, a.Coprime q →
        |logPrimeResidue P q a - Y / q.totient| ≤ E q) →
      let S : ℂ := ∏' p : ℕ, singularPrimeFactor (j+j) h p
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      let main : ℂ := (scale*S) * ∫ y, W y * repeatedCoordinateKernel h y
      |divisorCorrelation P (boundedCorrelationTuples (j+j) N) h
        (fun d => truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd j i)) *
          truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.natAdd j i))) / Y - main.re| ≤
        B * (∑ q ∈ squarefreeCorrelationModuli N,
          ((2 ^ (j+j)) ^ q.primeFactors.card : ℕ) * E q) / Y +
          C * (Real.log L)^b * (‖scale‖ / Real.sqrt L) := by
  classical
  obtain ⟨F,W,hF,hFc,hmatch,hFs,hrep,hl,hright⟩ :=
    truncatedSimplex_paired_correlation_faces M j j w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  have hFm := paired_orthant_match_canonical M j j w χ F hmatch
  have hm : ∀ v : Fin (j+j) → ℝ, (∀ q, 0 ≤ v q) → F (WithLp.toLp 2 v) =
      ((orthantCumulative (lightTruncatedSimplexIntegrand M j w χ)
        (fun q => v (Fin.castAdd j q)) : ℝ) : ℂ) *
      ((orthantCumulative (lightTruncatedSimplexIntegrand M j w χ)
        (fun q => v (Fin.natAdd j q)) : ℝ) : ℂ) := by
    intro v hv
    simpa only [orthantCumulative, ← integral_complex_ofReal, apply_ite,
      Complex.ofReal_zero] using hmatch v hv
  have hphysical : ∀ h : Fin j → ℤ, Function.Injective h →
      (∫ y, W y * repeatedCoordinateKernel (Fin.append h h) y) =
        physicalPairOperators (fun v : Fin (j+j) → ℝ =>
          ((orthantCumulative (lightTruncatedSimplexIntegrand M j w χ)
            (fun q => v (Fin.castAdd j q)) : ℝ) : ℂ) *
          ((orthantCumulative (lightTruncatedSimplexIntegrand M j w χ)
            (fun q => v (Fin.natAdd j q)) : ℝ) : ℂ)) (diagonalPairList j) (fun _ => 0) := by
    intro h hh
    rw [diagonal_kernel_eq_physical_of_smooth F W hF hrep h hh]
    exact physicalPairOperators_congr_nonnegative _ _ hm (diagonalPairList j)
      (diagonalPairList_distinct j) (fun _ => 0) (fun _ => le_rfl)
  let F' : (Fin (j+j) → ℝ) → ℂ := fun v => F (WithLp.toLp 2 v)
  have hF' : ContDiff ℝ ∞ F' := hF.comp PiLp.contDiff_toLp
  have hrep' : fourierPhaseEval W = physicalDamp F' := by
    funext v
    exact (damped_representation_to_unit F W hrep v).symm
  have hm' : ∀ v : Fin (j+j) → ℝ, (∀ q, 0 ≤ v q) → F' v =
      ((orthantCumulative (lightTruncatedSimplexIntegrand M j w χ) (fun q => v (Fin.castAdd j q)) *
        orthantCumulative (lightTruncatedSimplexIntegrand M j w χ) (fun q => v (Fin.natAdd j q)) : ℝ) : ℂ) := by
    intro v hv
    simpa only [Complex.ofReal_mul] using hm v hv
  have htranslations : ∀ h : Fin j → ℤ, Function.Injective h →
      (∫ y, W y * repeatedCoordinateKernel (Fin.append h h) y) =
        pairTranslationChain (fun v : Fin (j+j) → ℝ =>
          (lightTruncatedSimplexIntegrand M j w χ (fun q => v (Fin.castAdd j q)) : ℂ) *
          (lightTruncatedSimplexIntegrand M j w χ (fun q => v (Fin.natAdd j q)) : ℂ))
            (diagonalPairList j) (fun _ => 0) := by
    intro h hh
    rw [diagonal_kernel_eq_physical_of_smooth F W hF hrep h hh]
    change physicalPairOperators F' (diagonalPairList j) (fun _ => 0) = _
    rw [physicalPairOperators_separate F' W hF' hrep']
    exact canonical_diagonal_translations_integrand M w χ ρ r hw hwcompact hχ hcut hvanish F' W hF' hrep' hm'
  have hsimplex : ∀ x : Fin (j+j) → ℝ, (∀ i, 0 ≤ x i) → ρ+ρ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0 := fun x hx hs => hFs x hx (le_of_lt hs)
  obtain ⟨C,b,hC,hcorr⟩ := simplex_prime_correlation_given_weight F W hrep (ρ+ρ) hsimplex
  refine ⟨W,htranslations,hphysical,hl,hright,C,b,hC,?_⟩
  filter_upwards [hcorr, eventually_gt_atTop (0:ℝ)] with L hcorrL hL
  intro h D N P Y B E hD hDexp hnz hbound hN hY hB hFbound hE hP hAP
  apply hcorrL h D N P _ Y B E hD hDexp hnz hbound hN hY hB
  · intro d
    simpa only [Complex.ofReal_mul] using (hFm L hL d).symm
  · exact hFbound
  · exact hE
  · exact hP
  · exact hAP


#print axioms diagonal_simplex_prime_correlation_with_translations
end PrimeShifts
