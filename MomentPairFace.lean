module
public import MomentOrthantFlat
@[expose] public section
namespace PrimeShifts
open MeasureTheory
open scoped SchwartzMap ContDiff

/-- If a paired compact extension agrees on the nonnegative orthant with a
left cumulative test times any right factor, then a left coordinate whose
integrand is supported away from zero has vanishing singleton contribution. -/
theorem pairedTest_left_singleton_zero {j k : ℕ}
    (F : EuclideanSpace ℝ (Fin (j+k)) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F)
    (f : (Fin j → ℝ) → ℝ) (H : (Fin k → ℝ) → ℂ)
    (hmatch : ∀ v : Fin (j+k) → ℝ, (∀ q, 0 ≤ v q) →
      F (WithLp.toLp 2 v) =
        ((∫ u : Fin j → ℝ, if ∀ q, v (Fin.castAdd k q) ≤ u q then f u else 0) : ℂ) *
          H (fun q => v (Fin.natAdd j q))) :
    ∃ W : 𝓢((Fin (j+k) → ℝ), ℂ), ∀ (v : Fin (j+k) → ℝ) (i : Fin j),
      (∀ q, 0 ≤ v q) → v (Fin.castAdd k i) = 0 →
      (∃ r : ℝ, 0 < r ∧ ∀ u, u i < r → f u = 0) →
      (∫ y, (coordinateModulation v y * W y) *
        (1 + Complex.I * (y (Fin.castAdd k i) : ℂ))) = 0 := by
  classical
  obtain ⟨W,hW⟩ := compactTest_singleton_flat_zero F hcompact hsmooth
  refine ⟨W, ?_⟩
  intro v i hv hvi hsupport
  apply hW v (Fin.castAdd k i)
  obtain ⟨r,hr,hzero⟩ := hsupport
  refine ⟨r,hr,?_⟩
  intro t ht htr
  let p : Fin (j+k) → ℝ := fun q => v q + if q = Fin.castAdd k i then t else 0
  have hp : ∀ q, 0 ≤ p q := by
    intro q
    dsimp [p]
    split_ifs <;> linarith [hv q]
  have hleft : (fun q : Fin j => p (Fin.castAdd k q)) =
      Function.update (fun q : Fin j => v (Fin.castAdd k q)) i t := by
    funext q
    by_cases hqi : q = i
    · subst q
      simp [p, hvi]
    · have hneq : Fin.castAdd k q ≠ Fin.castAdd k i := by
        intro he
        exact hqi ((Fin.castAdd_injective j k) he)
      simp [p, hqi, hneq]
  have hright : (fun q : Fin k => p (Fin.natAdd j q)) =
      (fun q : Fin k => v (Fin.natAdd j q)) := by
    funext q
    have hneq : Fin.natAdd j q ≠ Fin.castAdd k i := by
      intro he
      have hh := congrArg Fin.val he
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hh
      have hi := i.isLt
      omega
    simp [p,hneq]
  have hleft0 : Function.update (fun q : Fin j => v (Fin.castAdd k q)) i 0 =
      (fun q : Fin j => v (Fin.castAdd k q)) := by
    funext q
    by_cases hqi : q = i
    · subst q
      simp [hvi]
    · simp [hqi]
  change F (WithLp.toLp 2 p) = F (WithLp.toLp 2 v)
  rw [hmatch p hp, hmatch v hv, hright]
  simp_rw [fun q => congrFun hleft q]
  have hflat := orthant_integral_coordinate_flat f i r hzero
    (fun q => v (Fin.castAdd k q)) t 0 htr.le hr.le
  rw [hleft0] at hflat
  congr 1
  simpa only [← integral_complex_ofReal, apply_ite, Complex.ofReal_zero] using congrArg Complex.ofReal hflat

/-- If a paired compact extension agrees on the nonnegative orthant with a
right cumulative test times any left factor, then a right coordinate whose
integrand is supported away from zero has vanishing singleton contribution. -/
theorem pairedTest_right_singleton_zero {j k : ℕ}
    (F : EuclideanSpace ℝ (Fin (j+k)) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F)
    (f : (Fin k → ℝ) → ℝ) (H : (Fin j → ℝ) → ℂ)
    (hmatch : ∀ v : Fin (j+k) → ℝ, (∀ q, 0 ≤ v q) →
      F (WithLp.toLp 2 v) =
        H (fun q => v (Fin.castAdd k q)) *
        ((∫ u : Fin k → ℝ, if ∀ q, v (Fin.natAdd j q) ≤ u q then f u else 0) : ℂ)) :
    ∃ W : 𝓢((Fin (j+k) → ℝ), ℂ), ∀ (v : Fin (j+k) → ℝ) (i : Fin k),
      (∀ q, 0 ≤ v q) → v (Fin.natAdd j i) = 0 →
      (∃ r : ℝ, 0 < r ∧ ∀ u, u i < r → f u = 0) →
      (∫ y, (coordinateModulation v y * W y) *
        (1 + Complex.I * (y (Fin.natAdd j i) : ℂ))) = 0 := by
  classical
  obtain ⟨W,hW⟩ := compactTest_singleton_flat_zero F hcompact hsmooth
  refine ⟨W, ?_⟩
  intro v i hv hvi hsupport
  apply hW v (Fin.natAdd j i)
  obtain ⟨r,hr,hzero⟩ := hsupport
  refine ⟨r,hr,?_⟩
  intro t ht htr
  let p : Fin (j+k) → ℝ := fun q => v q + if q = Fin.natAdd j i then t else 0
  have hp : ∀ q, 0 ≤ p q := by
    intro q
    dsimp [p]
    split_ifs <;> linarith [hv q]
  have hright : (fun q : Fin k => p (Fin.natAdd j q)) =
      Function.update (fun q : Fin k => v (Fin.natAdd j q)) i t := by
    funext q
    by_cases hqi : q = i
    · subst q
      simp [p, hvi]
    · have hneq : Fin.natAdd j q ≠ Fin.natAdd j i := by
        intro he
        apply hqi
        apply Fin.ext
        have hh := congrArg Fin.val he
        simp only [Fin.val_natAdd] at hh
        omega
      simp [p, hqi, hneq]
  have hleft : (fun q : Fin j => p (Fin.castAdd k q)) =
      (fun q : Fin j => v (Fin.castAdd k q)) := by
    funext q
    have hneq : Fin.castAdd k q ≠ Fin.natAdd j i := by
      intro he
      have hh := congrArg Fin.val he
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hh
      have hq := q.isLt
      omega
    simp [p,hneq]
  have hright0 : Function.update (fun q : Fin k => v (Fin.natAdd j q)) i 0 =
      (fun q : Fin k => v (Fin.natAdd j q)) := by
    funext q
    by_cases hqi : q = i
    · subst q
      simp [hvi]
    · simp [hqi]
  change F (WithLp.toLp 2 p) = F (WithLp.toLp 2 v)
  rw [hmatch p hp, hmatch v hv, hleft]
  simp_rw [fun q => congrFun hright q]
  have hflat := orthant_integral_coordinate_flat f i r hzero
    (fun q => v (Fin.natAdd j q)) t 0 htr.le hr.le
  rw [hright0] at hflat
  congr 1
  simpa only [← integral_complex_ofReal, apply_ite, Complex.ofReal_zero] using congrArg Complex.ofReal hflat

#print axioms pairedTest_right_singleton_zero
#print axioms pairedTest_left_singleton_zero
end PrimeShifts
