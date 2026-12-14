module
public import MomentConditionedFaces
public import MomentDiagonalCorrelationSquare
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The same weight supplies the diagonal square kernel and class-conditioned correlation. -/
theorem diagonal_conditioned_correlation_with_square
    (M j : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) :
    ∃ Z : 𝓢((Fin (j+j) → ℝ), ℂ),
      (∀ h : Fin j → ℤ, Function.Injective h →
        (∫ y, Z y * repeatedCoordinateKernel (Fin.append h h) y) =
          ((∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
            (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ) : ℂ)) ∧
      (∀ (v : Fin (j+j) → ℝ) (i : Fin j), (∀ q, 0 ≤ v q) → v (Fin.castAdd j i) = 0 →
        (∫ y, (coordinateModulation v y * Z y) * (1 + Complex.I * (y (Fin.castAdd j i) : ℂ))) = 0) ∧
      (∀ (v : Fin (j+j) → ℝ) (i : Fin j), (∀ q, 0 ≤ v q) → v (Fin.natAdd j i) = 0 →
        (∫ y, (coordinateModulation v y * Z y) * (1 + Complex.I * (y (Fin.natAdd j i) : ℂ))) = 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (h : Fin (j+j) → ℤ) (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y H : ℝ) (b : ℕ),
      1 ≤ D → (D:ℝ) ≤ L^2 → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      Real.exp ((ρ+ρ)*L) ≤ N → 0 < Y → 0 ≤ H →
      (∀ d ∈ boundedCorrelationTuples (j+j) N,
        |truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd j i)) *
         truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.natAdd j i))| ≤ H) →
      (∀ p ∈ P, p.Prime ∧ N < p) →
      let W := primorial (smallRadiusCutoff L)
      b < W → b.Coprime W →
      let T := (boundedCorrelationTuples (j+j) N).filter (fun d => ∀ i, (d i).Coprime W)
      let Q := (squarefreeCorrelationModuli N).filter (fun q => q.Coprime W)
      let B : ℂ := ((W : ℂ) / (Nat.totient W : ℂ)) ^ (shiftValues h).card
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      let main : ℂ := (scale*B) * ∫ y, Z y * repeatedCoordinateKernel h y
      |divisorCorrelation (P.filter (fun p => p % W = b)) T h
        (fun d => truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd j i)) *
          truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.natAdd j i))) /
        (Y / (Nat.totient W : ℝ)) - main.re| ≤
        H * (∑ q ∈ Q, ((2 ^ (j+j)) ^ q.primeFactors.card : ℕ) *
          maxReducedProgressionError P Y (q*W)) / (Y / (Nat.totient W : ℝ)) +
          ‖scale*B‖ * ε := by
  classical
  obtain ⟨F,Z,hF,hFc,hmatch,hFs,hrep,hl,hright⟩ :=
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
      (∫ y, Z y * repeatedCoordinateKernel (Fin.append h h) y) =
        physicalPairOperators (fun v : Fin (j+j) → ℝ =>
          ((orthantCumulative (lightTruncatedSimplexIntegrand M j w χ)
            (fun q => v (Fin.castAdd j q)) : ℝ) : ℂ) *
          ((orthantCumulative (lightTruncatedSimplexIntegrand M j w χ)
            (fun q => v (Fin.natAdd j q)) : ℝ) : ℂ)) (diagonalPairList j) (fun _ => 0) := by
    intro h hh
    rw [diagonal_kernel_eq_physical_of_smooth F Z hF hrep h hh]
    exact physicalPairOperators_congr_nonnegative _ _ hm (diagonalPairList j)
      (diagonalPairList_distinct j) (fun _ => 0) (fun _ => le_rfl)
  let F' : (Fin (j+j) → ℝ) → ℂ := fun v => F (WithLp.toLp 2 v)
  have hF' : ContDiff ℝ ∞ F' := hF.comp PiLp.contDiff_toLp
  have hrep' : fourierPhaseEval Z = physicalDamp F' := by
    funext v
    exact (damped_representation_to_unit F Z hrep v).symm
  have hm' : ∀ v : Fin (j+j) → ℝ, (∀ q, 0 ≤ v q) → F' v =
      ((orthantCumulative (lightTruncatedSimplexIntegrand M j w χ) (fun q => v (Fin.castAdd j q)) *
        orthantCumulative (lightTruncatedSimplexIntegrand M j w χ) (fun q => v (Fin.natAdd j q)) : ℝ) : ℂ) := by
    intro v hv
    simpa only [Complex.ofReal_mul] using hm v hv
  have htranslations : ∀ h : Fin j → ℤ, Function.Injective h →
      (∫ y, Z y * repeatedCoordinateKernel (Fin.append h h) y) =
        pairTranslationChain (fun v : Fin (j+j) → ℝ =>
          (lightTruncatedSimplexIntegrand M j w χ (fun q => v (Fin.castAdd j q)) : ℂ) *
          (lightTruncatedSimplexIntegrand M j w χ (fun q => v (Fin.natAdd j q)) : ℂ))
            (diagonalPairList j) (fun _ => 0) := by
    intro h hh
    rw [diagonal_kernel_eq_physical_of_smooth F Z hF hrep h hh]
    change physicalPairOperators F' (diagonalPairList j) (fun _ => 0) = _
    rw [physicalPairOperators_separate F' Z hF' hrep']
    exact canonical_diagonal_translations_integrand M w χ ρ r hw hwcompact hχ hcut hvanish F' Z hF' hrep' hm'
  have hsquare : ∀ h : Fin j → ℤ, Function.Injective h →
      (∫ y, Z y * repeatedCoordinateKernel (Fin.append h h) y) =
        ((∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
          (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ) : ℂ) := by
    intro h hh
    rw [htranslations h hh, canonical_diagonal_translations_square M j w χ ρ r hw hwcompact hχ hcut hvanish]
  have hsimplex : ∀ x : Fin (j+j) → ℝ, (∀ i, 0 ≤ x i) → ρ+ρ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0 := fun x hx hs => hFs x hx (le_of_lt hs)
  have hcorr := simplex_conditioned_small_radius_correlation_given F Z hrep (ρ+ρ) hsimplex
  refine ⟨Z,hsquare,hl,hright,?_⟩
  intro ε hε
  filter_upwards [hcorr ε hε, eventually_gt_atTop (0:ℝ)] with L hL hLpos
  intro h D N P Y H b hD hDle hnz hbound hN hY hH hFbound hp
  apply hL h D N P _ Y H b hD hDle hnz hbound hN hY hH
  · intro d
    simpa only [Complex.ofReal_mul] using (hFm L hLpos d).symm
  · exact hFbound
  · exact hp

#print axioms diagonal_conditioned_correlation_with_square
end PrimeShifts
