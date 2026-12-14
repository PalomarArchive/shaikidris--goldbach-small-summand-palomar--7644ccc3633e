module
public import MomentMixedFaceExtension
public import MomentDampedShared
public import CorrelationGivenWeight
@[expose] public section
namespace PrimeShifts
open MeasureTheory Set
open scoped SchwartzMap ContDiff Topology

/-- Flatness at a coordinate face implies singleton cancellation for the
same damped Fourier weight used by the correlation theorem. -/
theorem given_weight_flat_face_zero {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ) (hsmooth : ContDiff ℝ ∞ F)
    (W : 𝓢((Fin m → ℝ), ℂ)) (hrep : CorrelationDampedRep F W)
    (v : Fin m → ℝ) (i : Fin m)
    (hflat : ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 ≤ t → t < r →
      F (WithLp.toLp 2 (fun q => v q + if q = i then t else 0)) = F (WithLp.toLp 2 v)) :
    (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ))) = 0 := by
  obtain ⟨r,hr,hflat⟩ := hflat
  let line : ℝ → ℂ := fun t => F (WithLp.toLp 2 (fun q => v q + if q = i then t else 0))
  have heq : line =ᶠ[𝓝[Set.Ici (0:ℝ)] 0] (fun _ => F (WithLp.toLp 2 v)) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with t ht htr
    exact hflat t ht htr
  have hdc : HasDerivWithinAt line 0 (Set.Ici 0) 0 := by
    apply (hasDerivAt_const (0:ℝ) (F (WithLp.toLp 2 v))).hasDerivWithinAt.congr_of_eventuallyEq_of_mem heq
    exact Set.self_mem_Ici
  have hd : deriv line 0 = 0 := hdc.deriv_eq_zero (uniqueDiffWithinAt_Ici 0)
  have hh := compactTest_given_weight_singleton F hsmooth W hrep v i
  change (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ))) =
    -(Complex.exp (∑ q, (v q : ℂ)) * deriv line 0) at hh
  simpa [hd] using hh

/-- Flatness of the right factor survives multiplication by an independent left factor. -/
theorem paired_test_right_flat {j k : ℕ} (F1 : (Fin j → ℝ) → ℝ) (F2 : (Fin k → ℝ) → ℝ)
    (r : ℝ) (hF2 : ∀ v : Fin k → ℝ, (∀ q, 0 ≤ v q) → ∀ (i : Fin k) (s t : ℝ),
      0 ≤ s → 0 ≤ t → s ≤ r → t ≤ r → F2 (Function.update v i s) = F2 (Function.update v i t))
    (v : Fin (j+k) → ℝ) (i : Fin k) (hv : ∀ q, 0 ≤ v q)
    (hvi : v (Fin.natAdd j i) = 0) (t : ℝ) (ht : 0 ≤ t) (htr : t ≤ r) (hr : 0 ≤ r) :
    let p : Fin (j+k) → ℝ := fun q => v q + if q = Fin.natAdd j i then t else 0
    F1 (fun q => p (Fin.castAdd k q)) * F2 (fun q => p (Fin.natAdd j q)) =
      F1 (fun q => v (Fin.castAdd k q)) * F2 (fun q => v (Fin.natAdd j q)) := by
  classical
  let p : Fin (j+k) → ℝ := fun q => v q + if q = Fin.natAdd j i then t else 0
  have hright : (fun q : Fin k => p (Fin.natAdd j q)) =
      Function.update (fun q : Fin k => v (Fin.natAdd j q)) i t := by
    funext q
    by_cases hqi : q = i
    · subst q; simp [p,hvi]
    · have hneq : Fin.natAdd j q ≠ Fin.natAdd j i := by
        intro he; apply hqi; apply Fin.ext
        have hh := congrArg Fin.val he
        simp only [Fin.val_natAdd] at hh
        omega
      simp [p,hqi,hneq]
  have hleft : (fun q : Fin j => p (Fin.castAdd k q)) =
      (fun q : Fin j => v (Fin.castAdd k q)) := by
    funext q
    have hneq : Fin.castAdd k q ≠ Fin.natAdd j i := by
      intro he; have hh := congrArg Fin.val he
      simp only [Fin.val_castAdd,Fin.val_natAdd] at hh
      have hq := q.isLt
      omega
    simp [p,hneq]
  have hright0 : Function.update (fun q : Fin k => v (Fin.natAdd j q)) i 0 =
      (fun q : Fin k => v (Fin.natAdd j q)) := by
    funext q
    by_cases hqi : q = i
    · subst q; simp [hvi]
    · simp [hqi]
  dsimp only
  change F1 (fun q => p (Fin.castAdd k q)) * F2 (fun q => p (Fin.natAdd j q)) = _
  rw [hleft,hright]
  have hh := hF2 (fun q => v (Fin.natAdd j q)) (fun q => hv _) i t 0 ht (by norm_num) htr hr
  rw [hright0] at hh
  rw [hh]

/-- Flatness of the left factor survives multiplication by an independent right factor. -/
theorem paired_test_left_flat {j k : ℕ} (F1 : (Fin j → ℝ) → ℝ) (F2 : (Fin k → ℝ) → ℝ)
    (r : ℝ) (hF1 : ∀ v : Fin j → ℝ, (∀ q, 0 ≤ v q) → ∀ (i : Fin j) (s t : ℝ),
      0 ≤ s → 0 ≤ t → s ≤ r → t ≤ r → F1 (Function.update v i s) = F1 (Function.update v i t))
    (v : Fin (j+k) → ℝ) (i : Fin j) (hv : ∀ q, 0 ≤ v q)
    (hvi : v (Fin.castAdd k i) = 0) (t : ℝ) (ht : 0 ≤ t) (htr : t ≤ r) (hr : 0 ≤ r) :
    let p : Fin (j+k) → ℝ := fun q => v q + if q = Fin.castAdd k i then t else 0
    F1 (fun q => p (Fin.castAdd k q)) * F2 (fun q => p (Fin.natAdd j q)) =
      F1 (fun q => v (Fin.castAdd k q)) * F2 (fun q => v (Fin.natAdd j q)) := by
  classical
  let p : Fin (j+k) → ℝ := fun q => v q + if q = Fin.castAdd k i then t else 0
  have hleft : (fun q : Fin j => p (Fin.castAdd k q)) =
      Function.update (fun q : Fin j => v (Fin.castAdd k q)) i t := by
    funext q
    by_cases hqi : q = i
    · subst q; simp [p,hvi]
    · have hneq : Fin.castAdd k q ≠ Fin.castAdd k i := by
        intro he; exact hqi ((Fin.castAdd_injective j k) he)
      simp [p,hqi,hneq]
  have hright : (fun q : Fin k => p (Fin.natAdd j q)) =
      (fun q : Fin k => v (Fin.natAdd j q)) := by
    funext q
    have hneq : Fin.natAdd j q ≠ Fin.castAdd k i := by
      intro he; have hh := congrArg Fin.val he
      simp only [Fin.val_castAdd,Fin.val_natAdd] at hh
      have hi := i.isLt
      omega
    simp [p,hneq]
  have hleft0 : Function.update (fun q : Fin j => v (Fin.castAdd k q)) i 0 =
      (fun q : Fin j => v (Fin.castAdd k q)) := by
    funext q
    by_cases hqi : q = i
    · subst q; simp [hvi]
    · simp [hqi]
  dsimp only
  change F1 (fun q => p (Fin.castAdd k q)) * F2 (fun q => p (Fin.natAdd j q)) = _
  rw [hleft,hright]
  have hh := hF1 (fun q => v (Fin.castAdd k q)) (fun q => hv _) i t 0 ht (by norm_num) htr hr
  rw [hleft0] at hh
  rw [hh]

#print axioms paired_test_left_flat
#print axioms paired_test_right_flat
#print axioms given_weight_flat_face_zero
end PrimeShifts
