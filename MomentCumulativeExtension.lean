module
public import MomentCumulativeSmooth
public import MomentCumulativeSupport
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory Set
open scoped ContDiff

/-- A smooth simplex-supported function's cumulative integral has a smooth
compact extension that agrees on the entire nonnegative orthant and retains
the simplex support condition there. -/
theorem exists_cumulative_smooth_compact_extension {j : ℕ}
    (f : (Fin j → ℝ) → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f)
    (hSupport : ∀ u, (∀ i, 0 ≤ u i) → ρ ≤ ∑ i, u i → f u = 0) :
    ∃ F : (Fin j → ℝ) → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ t, (∀ i, 0 ≤ t i) → F t = orthantCumulative f t) ∧
      (∀ t, (∀ i, 0 ≤ t i) → ρ ≤ ∑ i, t i → F t = 0) := by
  classical
  obtain ⟨b,hb,hbc,_,hone,_⟩ := exists_simplex_cutoff ρ (ρ+1) hρ (by linarith)
  let B : (Fin j → ℝ) → ℝ := fun t => ∏ i, b (t i)
  let F : (Fin j → ℝ) → ℝ := fun t => B t * orthantCumulative f t
  have hB : ContDiff ℝ ∞ B := by
    dsimp [B]
    apply contDiff_prod
    intro i hi
    exact hb.comp (contDiff_apply ℝ (fun _ : Fin j => ℝ) i)
  have hBc : HasCompactSupport B := by
    let C : Set (Fin j → ℝ) := Set.univ.pi (fun _ => tsupport b)
    have hC : IsCompact C := isCompact_univ_pi (fun _ => hbc)
    apply HasCompactSupport.intro hC
    intro t ht
    by_contra hn
    apply ht
    intro i hi
    have hbi : b (t i) ≠ 0 := by
      intro hz
      have hp : B t = 0 := Finset.prod_eq_zero (mem_univ i) hz
      exact hn hp
    exact subset_tsupport b hbi
  refine ⟨F, hB.mul (orthantCumulative_contDiff f hf hcompact), hBc.mul_right, ?_, ?_⟩
  · intro t ht
    by_cases hz : ρ ≤ ∑ i, t i
    · have hc := orthantCumulative_simplex_support f ρ hSupport t ht hz
      simp [F,hc]
    · have hB1 : B t = 1 := by
        dsimp [B]
        apply Finset.prod_eq_one
        intro i hi
        apply hone
        rw [abs_of_nonneg (ht i)]
        have hle : t i ≤ ∑ i, t i := Finset.single_le_sum (fun i hi => ht i) (mem_univ i)
        linarith
      simp [F,hB1]
  · intro t ht hs
    have hc := orthantCumulative_simplex_support f ρ hSupport t ht hs
    simp [F,hc]

#print axioms exists_cumulative_smooth_compact_extension
end PrimeShifts
