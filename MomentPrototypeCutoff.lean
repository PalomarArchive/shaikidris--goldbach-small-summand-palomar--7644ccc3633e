module
public import MomentRescaleRegularity
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
@[expose] public section
namespace PrimeShifts
open Set Metric
open scoped ContDiff Topology

/-- A smooth cutoff for the manuscript's truncated reciprocal prototype:
one on [2,R/2], zero outside [1,R], and bounded between zero and one. -/
theorem prototype_reciprocal_cutoff (R : ℝ) (hR : 8 ≤ R) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ u, 0 ≤ φ u ∧ φ u ≤ 1) ∧
      (∀ u, 2 ≤ u → u ≤ R/2 → φ u = 1) ∧
      (∀ u, u ≤ 1 ∨ R ≤ u → φ u = 0) := by
  let c : ℝ := R/4 + 1
  let f : ContDiffBump c :=
    { rIn := R/4 - 1
      rOut := R/4
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  refine ⟨f, f.contDiff, f.hasCompactSupport, ?_, ?_, ?_⟩
  · intro u
    exact ⟨f.nonneg, f.le_one⟩
  · intro u hu hU
    apply f.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    dsimp [f,c]
    rw [abs_le]
    constructor <;> linarith
  · intro u hu
    have hnot : u ∉ Metric.ball c f.rOut := by
      rw [Metric.mem_ball, Real.dist_eq]
      dsimp [f,c]
      intro h
      have hh := abs_lt.mp h
      rcases hu with hu | hu <;> linarith
    have hnot' : u ∉ Function.support f := by rwa [f.support_eq]
    simpa only [Function.mem_support, not_ne_iff] using hnot'

/-- The smooth truncated reciprocal itself. Its remaining integral bounds
are the quantitative input required for the prototype construction. -/
theorem prototype_smooth_truncated_reciprocal (R : ℝ) (hR : 8 ≤ R) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ u, 0 ≤ g u) ∧
      (∀ u, 2 ≤ u → u ≤ R/2 → g u = 1/u) ∧
      (∀ u, u ≤ 1 ∨ R ≤ u → g u = 0) ∧
      (∀ u, 0 < u → g u ≤ 1/u) := by
  obtain ⟨φ,hφ,hcompact,hbound,hone,hzero⟩ := prototype_reciprocal_cutoff R hR
  let g := fun u : ℝ => φ u / u
  have hsmooth : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro u
    by_cases hu : u = 0
    · subst u
      apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ => (0:ℝ)) 0).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds (show (0:ℝ) < 1 by norm_num)] with y hy
      simp [g,hzero y (Or.inl hy.le)]
    · exact hφ.contDiffAt.div contDiffAt_id hu
  have hgsupport : HasCompactSupport g := by
    change HasCompactSupport (φ * (fun u : ℝ => u⁻¹))
    exact hcompact.mul_right
  refine ⟨g, hsmooth, hgsupport, ?_, ?_, ?_, ?_⟩
  · intro u
    by_cases hu : u ≤ 1
    · simp [g,hzero u (Or.inl hu)]
    · have hupos : 0 ≤ u := by linarith
      exact div_nonneg (hbound u).1 hupos
  · intro u hu hU
    simp [g,hone u hu hU]
  · intro u hu
    simp [g,hzero u hu]
  · intro u hu
    apply (div_le_div_iff₀ hu hu).2
    nlinarith [(hbound u).2]

#print axioms prototype_smooth_truncated_reciprocal
#print axioms prototype_reciprocal_cutoff
end PrimeShifts
