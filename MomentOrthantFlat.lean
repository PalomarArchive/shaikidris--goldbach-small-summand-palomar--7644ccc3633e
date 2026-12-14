module
public import MomentDampedBoundary
@[expose] public section
namespace PrimeShifts
open MeasureTheory Filter
open scoped SchwartzMap Topology ContDiff

/-- If the integrand vanishes below a coordinate threshold, moving the
orthant boundary anywhere below that threshold leaves its integral unchanged. -/
theorem orthant_integral_coordinate_flat {m : ℕ} (f : (Fin m → ℝ) → ℝ)
    (i : Fin m) (r : ℝ) (hzero : ∀ u, u i < r → f u = 0)
    (v : Fin m → ℝ) (s t : ℝ) (hs : s ≤ r) (ht : t ≤ r) :
    (∫ u : Fin m → ℝ, if ∀ q, Function.update v i s q ≤ u q then f u else 0) =
    (∫ u : Fin m → ℝ, if ∀ q, Function.update v i t q ≤ u q then f u else 0) := by
  classical
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : u i < r
  · simp [hzero u hu]
  · have hcond : (∀ q, Function.update v i s q ≤ u q) ↔
        (∀ q, Function.update v i t q ≤ u q) := by
      constructor <;> intro h q
      · by_cases hq : q = i
        · subst q
          simp only [Function.update_self]
          linarith
        · simpa [Function.update_of_ne hq] using h q
      · by_cases hq : q = i
        · subst q
          simp only [Function.update_self]
          linarith
        · simpa [Function.update_of_ne hq] using h q
    rw [if_congr hcond rfl rfl]

/-- A test that is constant immediately to the right of a coordinate face
has zero singleton Fourier contribution on that face. -/
theorem compactTest_singleton_flat_zero {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F) :
    ∃ W : 𝓢((Fin m → ℝ), ℂ), ∀ (v : Fin m → ℝ) (i : Fin m),
      (∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 ≤ t → t < r →
        F (WithLp.toLp 2 (fun q => v q + if q = i then t else 0)) = F (WithLp.toLp 2 v)) →
      (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ))) = 0 := by
  obtain ⟨W, hW⟩ := compactTest_singleton_factor F hcompact hsmooth
  refine ⟨W, ?_⟩
  intro v i hflat
  obtain ⟨r, hr, hflat⟩ := hflat
  let line : ℝ → ℂ := fun t => F (WithLp.toLp 2 (fun q => v q + if q = i then t else 0))
  have heq : line =ᶠ[𝓝[Set.Ici (0:ℝ)] 0] (fun _ => F (WithLp.toLp 2 v)) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with t ht htr
    exact hflat t ht htr
  have hdc : HasDerivWithinAt line 0 (Set.Ici 0) 0 := by
    apply (hasDerivAt_const (0:ℝ) (F (WithLp.toLp 2 v))).hasDerivWithinAt.congr_of_eventuallyEq_of_mem heq
    exact Set.self_mem_Ici
  have hd : deriv line 0 = 0 := hdc.deriv_eq_zero (uniqueDiffWithinAt_Ici 0)
  have hh := hW v i
  change (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ))) =
    -(Complex.exp (∑ q, (v q : ℂ)) * deriv line 0) at hh
  simpa [hd] using hh

/-- For a compact extension of an orthant cumulative test, a coordinate face
below the integrand's support has zero singleton Fourier contribution. -/
theorem compactTest_orthant_singleton_zero {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F)
    (f : (Fin m → ℝ) → ℝ)
    (hmatch : ∀ v : Fin m → ℝ, (∀ q, 0 ≤ v q) →
      F (WithLp.toLp 2 v) = ((∫ u : Fin m → ℝ, if ∀ q, v q ≤ u q then f u else 0) : ℂ)) :
    ∃ W : 𝓢((Fin m → ℝ), ℂ), ∀ (v : Fin m → ℝ) (i : Fin m),
      (∀ q, 0 ≤ v q) → v i = 0 →
      (∃ r : ℝ, 0 < r ∧ ∀ u, u i < r → f u = 0) →
      (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ))) = 0 := by
  classical
  obtain ⟨W,hW⟩ := compactTest_singleton_flat_zero F hcompact hsmooth
  refine ⟨W, ?_⟩
  intro v i hv hvi hsupport
  apply hW v i
  obtain ⟨r,hr,hzero⟩ := hsupport
  refine ⟨r,hr,?_⟩
  intro t ht htr
  have heq : (fun q => v q + if q = i then t else 0) = Function.update v i t := by
    funext q
    by_cases hqi : q = i
    · subst q
      simp [hvi]
    · simp [hqi, Function.update_of_ne hqi]
  have hnonneg : ∀ q, 0 ≤ Function.update v i t q := by
    intro q
    by_cases hqi : q = i
    · subst q
      simpa using ht
    · simpa [Function.update_of_ne hqi] using hv q
  have hvzero : Function.update v i 0 = v := by
    funext q
    by_cases hqi : q = i
    · subst q
      simp [hvi]
    · simp [Function.update_of_ne hqi]
  rw [heq, hmatch _ hnonneg, hmatch v hv]
  have hflat := orthant_integral_coordinate_flat f i r hzero v t 0 htr.le hr.le
  rw [hvzero] at hflat
  simpa only [← integral_complex_ofReal, apply_ite, Complex.ofReal_zero] using congrArg Complex.ofReal hflat

#print axioms compactTest_orthant_singleton_zero
#print axioms compactTest_singleton_flat_zero
#print axioms orthant_integral_coordinate_flat
end PrimeShifts
