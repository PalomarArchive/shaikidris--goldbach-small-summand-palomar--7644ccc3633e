module
public import MomentOrthantExtensionLight
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory Set
open scoped ContDiff SchwartzMap

/-- The product/cutoff test family is smooth, compactly supported, and
vanishes outside the target simplex on the nonnegative orthant. -/
theorem light_smooth_simplex_test_family (j : ℕ) (w χ : ℝ → ℝ) (ρ : ℝ)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0) :
    let f : (Fin j → ℝ) → ℝ := fun t => (-1:ℝ)^j * χ (∑ i, t i) * ∏ i, w (t i)
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      ∀ t, (∀ i, 0 ≤ t i) → ρ ≤ ∑ i, t i → f t = 0 := by
  classical
  dsimp only
  have hsum : ContDiff ℝ ∞ (fun t : Fin j → ℝ => ∑ i, t i) := by
    apply ContDiff.sum
    intro i hi
    exact contDiff_apply ℝ (fun _ : Fin j => ℝ) i
  have hprod : ContDiff ℝ ∞ (fun t : Fin j → ℝ => ∏ i, w (t i)) := by
    apply contDiff_prod
    intro i hi
    exact hw.comp (contDiff_apply ℝ (fun _ : Fin j => ℝ) i)
  constructor
  · exact (contDiff_const.mul (hχ.comp hsum)).mul hprod
  constructor
  · let C : Set (Fin j → ℝ) := Set.univ.pi (fun _ => tsupport w)
    have hC : IsCompact C := isCompact_univ_pi (fun _ => hwcompact)
    apply HasCompactSupport.intro hC
    intro t ht
    by_contra hn
    apply ht
    intro i hi
    have hwi : w (t i) ≠ 0 := by
      intro hz
      have hp : (∏ i, w (t i)) = 0 := Finset.prod_eq_zero (mem_univ i) hz
      exact hn (by rw [hp, mul_zero])
    exact subset_tsupport w hwi
  · intro t ht hs
    have hsum0 : 0 ≤ ∑ i, t i := Finset.sum_nonneg (fun i hi => ht i)
    rw [hcut _ (by rw [abs_of_nonneg hsum0]; exact hs), mul_zero, zero_mul]


/-- The actual integrand includes the zero branch above the fixed truncation. -/
noncomputable def lightTruncatedSimplexIntegrand (M j : ℕ) (w χ : ℝ → ℝ)
    (u : Fin j → ℝ) : ℝ :=
  if j ≤ M then (-1:ℝ)^j * χ (∑ q, u q) * ∏ q, w (u q) else 0

theorem lightTruncatedSimplex_properties (M j : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) :
    ContDiff ℝ ∞ (lightTruncatedSimplexIntegrand M j w χ) ∧
    HasCompactSupport (lightTruncatedSimplexIntegrand M j w χ) ∧
    (∀ u, (∀ q, 0 ≤ u q) → ρ ≤ ∑ q, u q → lightTruncatedSimplexIntegrand M j w χ u = 0) ∧
    (∀ i u, u i < r → lightTruncatedSimplexIntegrand M j w χ u = 0) := by
  classical
  by_cases hj : j ≤ M
  · have hh := light_smooth_simplex_test_family j w χ ρ hw hwcompact hχ hcut
    have heq : lightTruncatedSimplexIntegrand M j w χ =
        (fun u : Fin j → ℝ => (-1:ℝ)^j * χ (∑ q, u q) * ∏ q, w (u q)) := by
      funext u
      simp [lightTruncatedSimplexIntegrand, hj]
    rw [heq]
    refine ⟨hh.1,hh.2.1,hh.2.2,?_⟩
    intro i u hui
    exact simplex_product_support_below w χ r hvanish i u hui
  · have heq : lightTruncatedSimplexIntegrand M j w χ = 0 := by
      funext u
      simp [lightTruncatedSimplexIntegrand, hj]
    rw [heq]
    exact ⟨contDiff_const,HasCompactSupport.zero,by simp,by simp⟩

/-- Paired truncated simplex tests have a common compact extension and its
actual damped Fourier weight; both singleton-face cancellations are valid. -/
theorem truncatedSimplex_paired_correlation_faces (M j k : ℕ)
    (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hvanish : ∀ x, x < r → w x = 0) :
    ∃ (F : EuclideanSpace ℝ (Fin (j+k)) → ℂ) (W : 𝓢((Fin (j+k) → ℝ), ℂ)),
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ v : Fin (j+k) → ℝ, (∀ q, 0 ≤ v q) → F (WithLp.toLp 2 v) =
        ((∫ u : Fin j → ℝ, if ∀ q, v (Fin.castAdd k q) ≤ u q then
          lightTruncatedSimplexIntegrand M j w χ u else 0) : ℂ) *
        ((∫ u : Fin k → ℝ, if ∀ q, v (Fin.natAdd j q) ≤ u q then
          lightTruncatedSimplexIntegrand M k w χ u else 0) : ℂ)) ∧
      (∀ v : Fin (j+k) → ℝ, (∀ q, 0 ≤ v q) → ρ + ρ ≤ ∑ q, v q → F (WithLp.toLp 2 v) = 0) ∧
      (∀ x : Fin (j+k) → ℝ,
        F (WithLp.toLp 2 x) = ∫ y : Fin (j+k) → ℝ,
          Complex.exp ((-(∑ i, (x i : ℂ))) -
            ((inner ℝ (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (j+k)))
              (WithLp.toLp 2 x) : ℝ) : ℂ) * Complex.I) * W y) ∧
      (∀ (v : Fin (j+k) → ℝ) (i : Fin j), (∀ q, 0 ≤ v q) → v (Fin.castAdd k i) = 0 →
        (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y (Fin.castAdd k i) : ℂ))) = 0) ∧
      (∀ (v : Fin (j+k) → ℝ) (i : Fin k), (∀ q, 0 ≤ v q) → v (Fin.natAdd j i) = 0 →
        (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y (Fin.natAdd j i) : ℂ))) = 0) := by
  have hf := lightTruncatedSimplex_properties M j w χ ρ r hw hwc hχ hcut hvanish
  have hg := lightTruncatedSimplex_properties M k w χ ρ r hw hwc hχ hcut hvanish
  obtain ⟨F,W,hF,hFc,hmatch,hrep,hleft,hright⟩ :=
    existsPaired_correlation_weight_faces
      (lightTruncatedSimplexIntegrand M j w χ) (lightTruncatedSimplexIntegrand M k w χ)
      ρ ρ hρ hρ hf.1 hf.2.1 hg.1 hg.2.1 hf.2.2.1 hg.2.2.1
  have hFs : ∀ v : Fin (j+k) → ℝ, (∀ q, 0 ≤ v q) → ρ + ρ ≤ ∑ q, v q → F (WithLp.toLp 2 v) = 0 := by
    intro v hv hs
    rw [Fin.sum_univ_add] at hs
    by_cases hl : ρ ≤ ∑ q : Fin j, v (Fin.castAdd k q)
    · have hz := lightOrthant_simplex_support (lightTruncatedSimplexIntegrand M j w χ) ρ hf.2.2.1
        (fun q => v (Fin.castAdd k q)) (fun q => hv _) hl
      have hzc : (∫ u : Fin j → ℝ, if ∀ q, v (Fin.castAdd k q) ≤ u q then
          (lightTruncatedSimplexIntegrand M j w χ u : ℂ) else 0) = 0 := by
        have hh : ((orthantCumulative (lightTruncatedSimplexIntegrand M j w χ) (fun q => v (Fin.castAdd k q)) : ℝ) : ℂ) = 0 := by exact_mod_cast hz
        simpa only [orthantCumulative, ← integral_complex_ofReal, apply_ite, Complex.ofReal_zero] using hh
      rw [hmatch v hv, hzc]
      simp
    · have hr' : ρ ≤ ∑ q : Fin k, v (Fin.natAdd j q) := by linarith
      have hz := lightOrthant_simplex_support (lightTruncatedSimplexIntegrand M k w χ) ρ hg.2.2.1
        (fun q => v (Fin.natAdd j q)) (fun q => hv _) hr'
      have hzc : (∫ u : Fin k → ℝ, if ∀ q, v (Fin.natAdd j q) ≤ u q then
          (lightTruncatedSimplexIntegrand M k w χ u : ℂ) else 0) = 0 := by
        have hh : ((orthantCumulative (lightTruncatedSimplexIntegrand M k w χ) (fun q => v (Fin.natAdd j q)) : ℝ) : ℂ) = 0 := by exact_mod_cast hz
        simpa only [orthantCumulative, ← integral_complex_ofReal, apply_ite, Complex.ofReal_zero] using hh
      rw [hmatch v hv, hzc]
      simp
  refine ⟨F,W,hF,hFc,hmatch,hFs,hrep,?_,?_⟩
  · intro v i hv hvi
    exact hleft v i hv hvi ⟨r,hr,fun u hu => hf.2.2.2 i u hu⟩
  · intro v i hv hvi
    exact hright v i hv hvi ⟨r,hr,fun u hu => hg.2.2.2 i u hu⟩

/-- The short-path orthant test is exactly the canonical divisor test. -/
theorem truncated_integral_eq_canonical (M j : ℕ) (w χ : ℝ → ℝ) (L : ℝ) (d : Fin j → ℕ) :
    (∫ u : Fin j → ℝ, if ∀ q, Real.log (d q) / L ≤ u q then
      lightTruncatedSimplexIntegrand M j w χ u else 0) =
        truncatedCumulativeSimplexTest M w χ L j d := by
  classical
  by_cases hj : j ≤ M
  · simp only [lightTruncatedSimplexIntegrand, truncatedCumulativeSimplexTest, hj, ↓reduceIte]
    rfl
  · simp [lightTruncatedSimplexIntegrand, truncatedCumulativeSimplexTest, hj]

/-- An orthant match for the shortened test is a match for the canonical
paired divisor weights at every positive logarithmic scale. -/
theorem paired_orthant_match_canonical (M j k : ℕ) (w χ : ℝ → ℝ)
    (F : EuclideanSpace ℝ (Fin (j+k)) → ℂ)
    (hmatch : ∀ v : Fin (j+k) → ℝ, (∀ q, 0 ≤ v q) → F (WithLp.toLp 2 v) =
        ((∫ u : Fin j → ℝ, if ∀ q, v (Fin.castAdd k q) ≤ u q then
          lightTruncatedSimplexIntegrand M j w χ u else 0) : ℂ) *
        ((∫ u : Fin k → ℝ, if ∀ q, v (Fin.natAdd j q) ≤ u q then
          lightTruncatedSimplexIntegrand M k w χ u else 0) : ℂ))
    (L : ℝ) (hL : 0 < L) (d : Fin (j+k) → ℕ) :
    F (WithLp.toLp 2 (fun q => Real.log (d q) / L)) =
      ((truncatedCumulativeSimplexTest M w χ L j (fun q => d (Fin.castAdd k q)) : ℝ) : ℂ) *
      ((truncatedCumulativeSimplexTest M w χ L k (fun q => d (Fin.natAdd j q)) : ℝ) : ℂ) := by
  have hn : ∀ q, 0 ≤ Real.log (d q) / L := fun q => div_nonneg (Real.log_natCast_nonneg _) hL.le
  rw [hmatch _ hn]
  have hleft := congrArg Complex.ofReal (truncated_integral_eq_canonical M j w χ L (fun q => d (Fin.castAdd k q)))
  have hright := congrArg Complex.ofReal (truncated_integral_eq_canonical M k w χ L (fun q => d (Fin.natAdd j q)))
  simp only [← integral_complex_ofReal, apply_ite, Complex.ofReal_zero] at hleft hright
  rw [hleft, hright]

#print axioms paired_orthant_match_canonical
#print axioms truncated_integral_eq_canonical
#print axioms truncatedSimplex_paired_correlation_faces
#print axioms lightTruncatedSimplex_properties
end PrimeShifts
