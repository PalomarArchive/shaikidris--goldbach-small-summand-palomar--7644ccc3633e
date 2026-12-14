module
public import MomentSimplexFace
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Topology.Homeomorph.Lemmas
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory Set
open scoped ContDiff SchwartzMap

/-- Independently supplied compact extensions of two cumulative tests yield a
compact extension of their product, preserving their values at every point of
the nonnegative orthant. -/
theorem exists_paired_orthant_extension {j k : ℕ}
    (f : (Fin j → ℝ) → ℝ) (g : (Fin k → ℝ) → ℝ)
    (F1 : (Fin j → ℝ) → ℝ) (F2 : (Fin k → ℝ) → ℝ)
    (hF1 : ContDiff ℝ ∞ F1) (hF1c : HasCompactSupport F1)
    (hF2 : ContDiff ℝ ∞ F2) (hF2c : HasCompactSupport F2)
    (hmatch1 : ∀ v, (∀ q, 0 ≤ v q) → F1 v =
      ∫ u, if ∀ q, v q ≤ u q then f u else 0)
    (hmatch2 : ∀ v, (∀ q, 0 ≤ v q) → F2 v =
      ∫ u, if ∀ q, v q ≤ u q then g u else 0) :
    ∃ F : EuclideanSpace ℝ (Fin (j+k)) → ℂ,
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      ∀ v : Fin (j+k) → ℝ, (∀ q, 0 ≤ v q) → F (WithLp.toLp 2 v) =
        ((∫ u : Fin j → ℝ, if ∀ q, v (Fin.castAdd k q) ≤ u q then f u else 0) : ℂ) *
        ((∫ u : Fin k → ℝ, if ∀ q, v (Fin.natAdd j q) ≤ u q then g u else 0) : ℂ) := by
  classical
  let left : (Fin (j+k) → ℝ) → (Fin j → ℝ) := fun t i => t (Fin.castAdd k i)
  let right : (Fin (j+k) → ℝ) → (Fin k → ℝ) := fun t i => t (Fin.natAdd j i)
  let P : (Fin (j+k) → ℝ) → ℝ := fun t => F1 (left t) * F2 (right t)
  have hl : ContDiff ℝ ∞ left := by
    apply contDiff_pi.mpr
    intro i
    exact contDiff_apply ℝ (fun _ : Fin (j+k) => ℝ) (Fin.castAdd k i)
  have hr : ContDiff ℝ ∞ right := by
    apply contDiff_pi.mpr
    intro i
    exact contDiff_apply ℝ (fun _ : Fin (j+k) => ℝ) (Fin.natAdd j i)
  have hP : ContDiff ℝ ∞ P := (hF1.comp hl).mul (hF2.comp hr)
  have hPc : HasCompactSupport P := by
    let C : Set (Fin (j+k) → ℝ) :=
      (tsupport F1 ×ˢ tsupport F2).image (fun q => Fin.append q.1 q.2)
    have hC : IsCompact C := (hF1c.prod hF2c).image (Fin.continuous_append j k)
    apply HasCompactSupport.intro hC
    intro t ht
    by_contra hn
    have hn' : F1 (left t) ≠ 0 ∧ F2 (right t) ≠ 0 := mul_ne_zero_iff.mp hn
    apply ht
    refine ⟨(left t, right t), ⟨subset_tsupport F1 hn'.1, subset_tsupport F2 hn'.2⟩, ?_⟩
    exact Fin.append_castAdd_natAdd
  let Q : EuclideanSpace ℝ (Fin (j+k)) → ℝ := fun z => P (WithLp.ofLp z)
  let R : EuclideanSpace ℝ (Fin (j+k)) → ℂ := fun z => (Q z : ℂ)
  have hQ : ContDiff ℝ ∞ Q := hP.comp PiLp.contDiff_ofLp
  have hQc : HasCompactSupport Q :=
    hPc.comp_homeomorph (PiLp.homeomorph 2 (fun _ : Fin (j+k) => ℝ))
  have hR : ContDiff ℝ ∞ R := Complex.ofRealCLM.contDiff.comp hQ
  have hRc : HasCompactSupport R := by
    change HasCompactSupport (Complex.ofRealCLM ∘ Q)
    exact hQc.comp_left rfl
  refine ⟨R,hR,hRc,?_⟩
  intro v hv
  change ((F1 (left v) * F2 (right v) : ℝ) : ℂ) = _
  rw [hmatch1 (left v) (fun q => hv _), hmatch2 (right v) (fun q => hv _)]
  push_cast
  simp only [← integral_complex_ofReal, apply_ite, Complex.ofReal_zero, left, right]

/-- The constructed paired extension supplies the matching hypothesis for
both singleton-face cancellation statements. -/
theorem paired_orthant_face_cancellations {j k : ℕ}
    (f : (Fin j → ℝ) → ℝ) (g : (Fin k → ℝ) → ℝ)
    (F1 : (Fin j → ℝ) → ℝ) (F2 : (Fin k → ℝ) → ℝ)
    (hF1 : ContDiff ℝ ∞ F1) (hF1c : HasCompactSupport F1)
    (hF2 : ContDiff ℝ ∞ F2) (hF2c : HasCompactSupport F2)
    (hmatch1 : ∀ v, (∀ q, 0 ≤ v q) → F1 v = ∫ u, if ∀ q, v q ≤ u q then f u else 0)
    (hmatch2 : ∀ v, (∀ q, 0 ≤ v q) → F2 v = ∫ u, if ∀ q, v q ≤ u q then g u else 0) :
    ∃ F : EuclideanSpace ℝ (Fin (j+k)) → ℂ,
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∃ W : 𝓢((Fin (j+k) → ℝ), ℂ), ∀ (v : Fin (j+k) → ℝ) (i : Fin j),
        (∀ q, 0 ≤ v q) → v (Fin.castAdd k i) = 0 →
        (∃ r : ℝ, 0 < r ∧ ∀ u, u i < r → f u = 0) →
        (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y (Fin.castAdd k i) : ℂ))) = 0) ∧
      (∃ W : 𝓢((Fin (j+k) → ℝ), ℂ), ∀ (v : Fin (j+k) → ℝ) (i : Fin k),
        (∀ q, 0 ≤ v q) → v (Fin.natAdd j i) = 0 →
        (∃ r : ℝ, 0 < r ∧ ∀ u, u i < r → g u = 0) →
        (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y (Fin.natAdd j i) : ℂ))) = 0) := by
  classical
  obtain ⟨F,hF,hFc,hmatch⟩ := exists_paired_orthant_extension f g F1 F2 hF1 hF1c hF2 hF2c hmatch1 hmatch2
  refine ⟨F,hF,hFc,?_,?_⟩
  · apply pairedTest_left_singleton_zero F hFc hF f
      (fun v => ((∫ u : Fin k → ℝ, if ∀ q, v q ≤ u q then g u else 0) : ℂ))
    exact hmatch
  · apply pairedTest_right_singleton_zero F hFc hF g
      (fun v => ((∫ u : Fin j → ℝ, if ∀ q, v q ≤ u q then f u else 0) : ℂ))
    exact hmatch

#print axioms paired_orthant_face_cancellations
#print axioms exists_paired_orthant_extension
end PrimeShifts
