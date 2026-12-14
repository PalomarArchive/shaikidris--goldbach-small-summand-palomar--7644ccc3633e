module
public import MomentCumulativeExtension
@[expose] public section
namespace PrimeShifts
open Finset
open scoped ContDiff

/-- Each actual truncated cumulative simplex test has a smooth compact
extension matching all nonnegative logarithmic divisor coordinates. -/
theorem exists_truncated_simplex_test_extension (M j : ℕ)
    (w χ : ℝ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0) :
    ∃ F : (Fin j → ℝ) → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ t, (∀ i, 0 ≤ t i) → ρ ≤ ∑ i, t i → F t = 0) ∧
      ∀ (L : ℝ), 0 < L → ∀ d : Fin j → ℕ,
        F (fun i => Real.log (d i) / L) = truncatedCumulativeSimplexTest M w χ L j d := by
  classical
  by_cases hj : j ≤ M
  · let f : (Fin j → ℝ) → ℝ := fun t =>
      (-1:ℝ)^j * χ (∑ i, t i) * ∏ i, w (t i)
    have htest := smooth_simplex_test_family j w χ ρ hw hwcompact hχ hcut
    obtain ⟨hf,hfc,hfs⟩ := htest
    obtain ⟨F,hF,hFc,hmatch,hFs⟩ :=
      exists_cumulative_smooth_compact_extension f ρ hρ hf hfc hfs
    refine ⟨F,hF,hFc,hFs,?_⟩
    intro L hL d
    have hnonneg : ∀ i, 0 ≤ Real.log (d i) / L :=
      fun i => div_nonneg (Real.log_natCast_nonneg _) hL.le
    rw [hmatch _ hnonneg]
    simp [truncatedCumulativeSimplexTest, hj, f]
  · refine ⟨0,contDiff_const,HasCompactSupport.zero,?_,?_⟩
    · intro t ht hs
      rfl
    · intro L hL d
      simp [truncatedCumulativeSimplexTest, hj]

#print axioms exists_truncated_simplex_test_extension
end PrimeShifts
