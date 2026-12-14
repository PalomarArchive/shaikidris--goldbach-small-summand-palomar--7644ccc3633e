module
public import MomentPairedOrthant
@[expose] public section
namespace PrimeShifts
open MeasureTheory
open scoped SchwartzMap ContDiff

theorem pairedTest_left_face_flat {j k : ℕ}
    (F : EuclideanSpace ℝ (Fin (j+k)) → ℂ)
    (f : (Fin j → ℝ) → ℝ) (H : (Fin k → ℝ) → ℂ)
    (hmatch : ∀ v : Fin (j+k) → ℝ, (∀ q, 0 ≤ v q) →
      F (WithLp.toLp 2 v) =
        ((∫ u : Fin j → ℝ, if ∀ q, v (Fin.castAdd k q) ≤ u q then f u else 0) : ℂ) *
          H (fun q => v (Fin.natAdd j q)))
    (v : Fin (j+k) → ℝ) (i : Fin j) (hv : ∀ q, 0 ≤ v q) (hvi : v (Fin.castAdd k i) = 0)
    (hsupport : ∃ r : ℝ, 0 < r ∧ ∀ u, u i < r → f u = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 ≤ t → t < r →
      F (WithLp.toLp 2 (fun q => v q + if q = Fin.castAdd k i then t else 0)) = F (WithLp.toLp 2 v) := by
  classical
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

theorem pairedTest_right_face_flat {j k : ℕ}
    (F : EuclideanSpace ℝ (Fin (j+k)) → ℂ)
    (f : (Fin k → ℝ) → ℝ) (H : (Fin j → ℝ) → ℂ)
    (hmatch : ∀ v : Fin (j+k) → ℝ, (∀ q, 0 ≤ v q) →
      F (WithLp.toLp 2 v) =
        H (fun q => v (Fin.castAdd k q)) *
        ((∫ u : Fin k → ℝ, if ∀ q, v (Fin.natAdd j q) ≤ u q then f u else 0) : ℂ))
    (v : Fin (j+k) → ℝ) (i : Fin k) (hv : ∀ q, 0 ≤ v q) (hvi : v (Fin.natAdd j i) = 0)
    (hsupport : ∃ r : ℝ, 0 < r ∧ ∀ u, u i < r → f u = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 ≤ t → t < r →
      F (WithLp.toLp 2 (fun q => v q + if q = Fin.natAdd j i then t else 0)) = F (WithLp.toLp 2 v) := by
  classical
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

/-- One Fourier weight works simultaneously for both sides of a compact
paired orthant test, including all their supported-away-from-zero faces. -/
theorem pairedTest_common_weight_faces {j k : ℕ}
    (F : EuclideanSpace ℝ (Fin (j+k)) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F)
    (f : (Fin j → ℝ) → ℝ) (g : (Fin k → ℝ) → ℝ)
    (hmatch : ∀ v : Fin (j+k) → ℝ, (∀ q, 0 ≤ v q) →
      F (WithLp.toLp 2 v) =
        ((∫ u : Fin j → ℝ, if ∀ q, v (Fin.castAdd k q) ≤ u q then f u else 0) : ℂ) *
        ((∫ u : Fin k → ℝ, if ∀ q, v (Fin.natAdd j q) ≤ u q then g u else 0) : ℂ)) :
    ∃ W : 𝓢((Fin (j+k) → ℝ), ℂ),
      (∀ (v : Fin (j+k) → ℝ) (i : Fin j), (∀ q, 0 ≤ v q) → v (Fin.castAdd k i) = 0 →
        (∃ r : ℝ, 0 < r ∧ ∀ u, u i < r → f u = 0) →
        (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y (Fin.castAdd k i) : ℂ))) = 0) ∧
      (∀ (v : Fin (j+k) → ℝ) (i : Fin k), (∀ q, 0 ≤ v q) → v (Fin.natAdd j i) = 0 →
        (∃ r : ℝ, 0 < r ∧ ∀ u, u i < r → g u = 0) →
        (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y (Fin.natAdd j i) : ℂ))) = 0) := by
  obtain ⟨W,hW⟩ := compactTest_singleton_flat_zero F hcompact hsmooth
  refine ⟨W,?_,?_⟩
  · intro v i hv hvi hsupport
    apply hW v (Fin.castAdd k i)
    apply pairedTest_left_face_flat F f
      (fun z => ((∫ u : Fin k → ℝ, if ∀ q, z q ≤ u q then g u else 0) : ℂ)) hmatch
      v i hv hvi hsupport
  · intro v i hv hvi hsupport
    apply hW v (Fin.natAdd j i)
    apply pairedTest_right_face_flat F g
      (fun z => ((∫ u : Fin j → ℝ, if ∀ q, z q ≤ u q then f u else 0) : ℂ)) hmatch
      v i hv hvi hsupport

/-- The constructed paired extension has one common weight for all of its
left and right singleton-face cancellations. -/
theorem constructedPairedTest_common_weight_faces {j k : ℕ}
    (f : (Fin j → ℝ) → ℝ) (g : (Fin k → ℝ) → ℝ)
    (F1 : (Fin j → ℝ) → ℝ) (F2 : (Fin k → ℝ) → ℝ)
    (hF1 : ContDiff ℝ ∞ F1) (hF1c : HasCompactSupport F1)
    (hF2 : ContDiff ℝ ∞ F2) (hF2c : HasCompactSupport F2)
    (hmatch1 : ∀ v, (∀ q, 0 ≤ v q) → F1 v = ∫ u, if ∀ q, v q ≤ u q then f u else 0)
    (hmatch2 : ∀ v, (∀ q, 0 ≤ v q) → F2 v = ∫ u, if ∀ q, v q ≤ u q then g u else 0) :
    ∃ F : EuclideanSpace ℝ (Fin (j+k)) → ℂ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      ∃ W : 𝓢((Fin (j+k) → ℝ), ℂ),
      (∀ (v : Fin (j+k) → ℝ) (i : Fin j), (∀ q, 0 ≤ v q) → v (Fin.castAdd k i) = 0 →
        (∃ r : ℝ, 0 < r ∧ ∀ u, u i < r → f u = 0) →
        (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y (Fin.castAdd k i) : ℂ))) = 0) ∧
      (∀ (v : Fin (j+k) → ℝ) (i : Fin k), (∀ q, 0 ≤ v q) → v (Fin.natAdd j i) = 0 →
        (∃ r : ℝ, 0 < r ∧ ∀ u, u i < r → g u = 0) →
        (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y (Fin.natAdd j i) : ℂ))) = 0) := by
  obtain ⟨F,hF,hFc,hmatch⟩ := exists_paired_orthant_extension f g F1 F2 hF1 hF1c hF2 hF2c hmatch1 hmatch2
  exact ⟨F,hF,hFc,pairedTest_common_weight_faces F hFc hF f g hmatch⟩

#print axioms constructedPairedTest_common_weight_faces
#print axioms pairedTest_common_weight_faces
#print axioms pairedTest_left_face_flat
#print axioms pairedTest_right_face_flat
end PrimeShifts
