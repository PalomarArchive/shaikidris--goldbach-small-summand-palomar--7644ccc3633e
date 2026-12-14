module
public import MomentActualExtension
public import MomentPairSimplex
public import Mathlib.Topology.Homeomorph.Lemmas
@[expose] public section
namespace PrimeShifts
open Finset Set
open scoped ContDiff

/-- Smooth compact extension of the product of the two actual cumulative
simplex tests, matching all logarithmic divisor coordinates. -/
theorem exists_paired_simplex_test_extension (M j k : ℕ)
    (w χ : ℝ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0) :
    ∃ F : (Fin (j+k) → ℝ) → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ t, (∀ i, 0 ≤ t i) → ρ+ρ < ∑ i, t i → F t = 0) ∧
      ∀ (L : ℝ), 0 < L → ∀ d : Fin (j+k) → ℕ,
        F (fun i => Real.log (d i) / L) =
          truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd k i)) *
          truncatedCumulativeSimplexTest M w χ L k (fun i => d (Fin.natAdd j i)) := by
  classical
  obtain ⟨F1,hF1,hF1c,hF1s,hF1m⟩ := exists_truncated_simplex_test_extension M j w χ ρ hρ hw hwcompact hχ hcut
  obtain ⟨F2,hF2,hF2c,hF2s,hF2m⟩ := exists_truncated_simplex_test_extension M k w χ ρ hρ hw hwcompact hχ hcut
  let left : (Fin (j+k) → ℝ) → (Fin j → ℝ) := fun t i => t (Fin.castAdd k i)
  let right : (Fin (j+k) → ℝ) → (Fin k → ℝ) := fun t i => t (Fin.natAdd j i)
  let F : (Fin (j+k) → ℝ) → ℝ := fun t => F1 (left t) * F2 (right t)
  have hl : ContDiff ℝ ∞ left := by
    apply contDiff_pi.mpr
    intro i
    exact contDiff_apply ℝ (fun _ : Fin (j+k) => ℝ) (Fin.castAdd k i)
  have hr : ContDiff ℝ ∞ right := by
    apply contDiff_pi.mpr
    intro i
    exact contDiff_apply ℝ (fun _ : Fin (j+k) => ℝ) (Fin.natAdd j i)
  have hFc : HasCompactSupport F := by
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
  refine ⟨F,(hF1.comp hl).mul (hF2.comp hr),hFc,?_,?_⟩
  · intro t ht hs
    rw [Fin.sum_univ_add] at hs
    by_cases h1 : ρ ≤ ∑ i : Fin j, t (Fin.castAdd k i)
    · have hz := hF1s (left t) (fun i => ht _) h1
      simp [F,hz]
    · have h2 : ρ ≤ ∑ i : Fin k, t (Fin.natAdd j i) := by linarith
      have hz := hF2s (right t) (fun i => ht _) h2
      simp [F,hz]
  · intro L hL d
    change F1 (fun i => Real.log (d (Fin.castAdd k i)) / L) *
      F2 (fun i => Real.log (d (Fin.natAdd j i)) / L) = _
    rw [hF1m L hL, hF2m L hL]

#print axioms exists_paired_simplex_test_extension
end PrimeShifts
