module
public import MomentPositiveOrthantTonelli
@[expose] public section
namespace PrimeShifts
open MeasureTheory Set Finset Filter
open scoped Topology ENNReal ContDiff SchwartzMap

/-- A finite nonnegative nested integral agrees with the complex Bochner
translation chain of its real part. Finiteness of the whole chain implies
all intermediate finiteness required almost everywhere. -/
theorem coordinateTranslationChain_eq_lintegral_toReal {j : ℕ}
    (F : (Fin j → ℝ) → ℝ≥0∞) (hF : Measurable F)
    (is : List (Fin j)) (hn : is.Nodup) (v : Fin j → ℝ)
    (hv : ∀ i ∈ is, v i = 0)
    (hfin : coordinateLTranslationChain F is v ≠ (∞ : ℝ≥0∞)) :
    coordinateTranslationChain (fun u => ((F u).toReal : ℂ)) is v =
      ((coordinateLTranslationChain F is v).toReal : ℂ) := by
  classical
  induction is generalizing v with
  | nil => rfl
  | cons i is ih =>
    have hni : i ∉ is := (List.nodup_cons.mp hn).1
    have htail : is.Nodup := (List.nodup_cons.mp hn).2
    have hv0 : v i = 0 := hv i (by simp)
    let z : ℝ → (Fin j → ℝ) := fun x q => v q + if q = i then x else 0
    have hz (x : ℝ) : ∀ q ∈ is, z x q = 0 := by
      intro q hq
      have hqi : q ≠ i := by
        intro he
        subst q
        exact hni hq
      simp [z,hqi,hv q (by simp [hq])]
    have he (x : ℝ) : z x = Function.update v i x := by
      funext q
      by_cases hqi : q = i
      · subst q
        simp [z,hv0]
      · simp [z,hqi]
    let T : ℝ → ℝ≥0∞ := fun x => coordinateLTranslationChain F is (z x)
    have hTeq : T = fun x => MeasureTheory.lmarginal
        (fun _ : Fin j => (volume : Measure ℝ).restrict (Set.Ioi 0)) is.toFinset F
          (Function.update v i x) := by
      funext x
      dsimp [T]
      rw [coordinateLTranslationChain_eq_marginal F hF is htail (z x) (hz x), he x]
    have hTm : Measurable T := by
      rw [hTeq]
      exact (hF.lmarginal (fun _ : Fin j => (volume : Measure ℝ).restrict (Set.Ioi 0))).comp
        (measurable_update v)
    have hTfin : (∫⁻ x : ℝ in Set.Ioi 0, T x) ≠ (∞ : ℝ≥0∞) := by
      simpa [coordinateLTranslationChain, T, z] using hfin
    have hae : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0:ℝ))), T x < (∞ : ℝ≥0∞) := ae_lt_top hTm hTfin
    have hpoint : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0:ℝ))),
        coordinateTranslationChain (fun u => ((F u).toReal : ℂ)) is (z x) = ((T x).toReal : ℂ) := by
      filter_upwards [hae] with x hx
      exact ih htail (z x) (hz x) hx.ne
    simp only [coordinateTranslationChain, coordinateLTranslationChain]
    change (∫ x : ℝ in Set.Ioi 0, coordinateTranslationChain (fun u => ((F u).toReal : ℂ)) is (z x)) =
      (((∫⁻ x : ℝ in Set.Ioi 0, T x).toReal : ℝ) : ℂ)
    rw [integral_congr_ae hpoint, integral_complex_ofReal]
    exact_mod_cast integral_toReal hTm.aemeasurable hae

/-- For a continuous compactly supported real test, the complex translation
chain of its square is its ordinary positive-orthant square integral. -/
theorem coordinateTranslationChain_square_orthant {j : ℕ}
    (f : (Fin j → ℝ) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    coordinateTranslationChain (fun u => (f u : ℂ)^2)
      (Finset.univ : Finset (Fin j)).toList (fun _ => 0) =
      ((∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)), (f u)^2 : ℝ) : ℂ) := by
  classical
  let S : Set (Fin j → ℝ) := Set.univ.pi (fun _ => Set.Ioi (0:ℝ))
  let H : (Fin j → ℝ) → ℝ≥0∞ := fun u => ENNReal.ofReal ((f u)^2)
  have hH : Measurable H := (hf.pow 2).measurable.ennreal_ofReal
  have hcompact : HasCompactSupport (fun u => (f u)^2) := by
    have hm : HasCompactSupport (fun u => f u * f u) := hfc.mul_right
    simpa [pow_two] using hm
  have hint : Integrable (fun u => (f u)^2) :=
    (hf.pow 2).integrable_of_hasCompactSupport hcompact
  have hfin : (∫⁻ u in S, H u) ≠ (∞ : ℝ≥0∞) := by
    exact (hint.integrableOn.lintegral_lt_top).ne
  have hcfin : coordinateLTranslationChain H (Finset.univ : Finset (Fin j)).toList (fun _ => 0) ≠ (∞ : ℝ≥0∞) := by
    rw [coordinateLTranslationChain_univ H hH]
    exact hfin
  have hb := coordinateTranslationChain_eq_lintegral_toReal H hH _
    (Finset.nodup_toList _) (fun _ => 0) (by simp) hcfin
  have he : (fun u => ((H u).toReal : ℂ)) = (fun u => (f u : ℂ)^2) := by
    funext u
    simp [H, sq_nonneg, Complex.ofReal_pow]
  rw [he, coordinateLTranslationChain_univ H hH] at hb
  have hi : (∫ u in S, (f u)^2 : ℝ) = (∫⁻ u in S, H u).toReal := by
    exact integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun u => sq_nonneg (f u)))
      ((hf.pow 2).aestronglyMeasurable)
  rw [hi]
  exact hb

/-- The canonical nested pair translations evaluate to the j-dimensional
positive-orthant square integral. -/
theorem canonical_diagonal_translations_square (M j : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) :
    pairTranslationChain (fun u : Fin (j+j) → ℝ =>
      (lightTruncatedSimplexIntegrand M j w χ (fun q => u (Fin.castAdd j q)) : ℂ) *
      (lightTruncatedSimplexIntegrand M j w χ (fun q => u (Fin.natAdd j q)) : ℂ))
      (diagonalPairList j) (fun _ => 0) =
      ((∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
        (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ) : ℂ) := by
  rw [canonical_diagonal_translations_reduce]
  have hf := lightTruncatedSimplex_properties M j w χ ρ r hw hwcompact hχ hcut hvanish
  exact coordinateTranslationChain_square_orthant _ hf.1.continuous hf.2.1

/-- The canonical diagonal Fourier coefficient has exactly the claimed
multidimensional positive-orthant square integral. -/
theorem canonical_diagonal_fourier_square (M j : ℕ) (w χ : ℝ → ℝ)
    (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) (h : Fin j → ℤ) (hh : Function.Injective h) :
    ∃ W : 𝓢((Fin (j+j) → ℝ), ℂ),
      (∫ y, W y * repeatedCoordinateKernel (Fin.append h h) y) =
      ((∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
        (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ) : ℂ) := by
  obtain ⟨W,hW⟩ := canonical_diagonal_fourier_translations M j w χ ρ r hρ hr
    hw hwcompact hχ hcut hvanish h hh
  refine ⟨W,?_⟩
  rw [hW, canonical_diagonal_translations_square M j w χ ρ r hw hwcompact hχ hcut hvanish]

#print axioms canonical_diagonal_fourier_square
#print axioms canonical_diagonal_translations_square
#print axioms coordinateTranslationChain_square_orthant
#print axioms coordinateTranslationChain_eq_lintegral_toReal
end PrimeShifts
