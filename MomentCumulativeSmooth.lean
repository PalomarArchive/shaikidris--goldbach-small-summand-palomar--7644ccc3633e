module
public import MomentCumulativeSymmetry
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory Set
open scoped ContDiff

/-- The cumulative orthant integral of a smooth compactly supported function
is smooth: it is the convolution with the negative-orthant indicator. -/
theorem orthantCumulative_contDiff {j : ℕ} (f : (Fin j → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f) :
    ContDiff ℝ ∞ (orthantCumulative f) := by
  classical
  let C : Set (Fin j → ℝ) := {x | ∀ i, x i ≤ 0}
  have hC : MeasurableSet C := by
    have h : C = ⋂ i : Fin j, {x : Fin j → ℝ | x i ≤ 0} := by
      ext x
      simp [C]
    rw [h]
    exact MeasurableSet.iInter (fun i => (isClosed_le (continuous_apply i) continuous_const).measurableSet)
  let g : (Fin j → ℝ) → ℝ := C.indicator (fun _ => 1)
  have hg : LocallyIntegrable g volume := by
    exact (locallyIntegrable_const (1:ℝ)).indicator hC
  have hconv : ContDiff ℝ ∞ (convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume) :=
    hcompact.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hf hg
  have heq : orthantCumulative f = convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume := by
    funext t
    unfold orthantCumulative
    rw [convolution_def]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [] with u
    have hc : t-u ∈ C ↔ ∀ i, t i ≤ u i := by
      simp only [C, Set.mem_setOf_eq, Pi.sub_apply, sub_nonpos]
    by_cases hu : ∀ i, t i ≤ u i
    · have hcu : t-u ∈ C := hc.mpr hu
      simp [hu, g, Set.indicator_of_mem hcu]
    · have hcu : t-u ∉ C := fun hh => hu (hc.mp hh)
      simp [hu, g, Set.indicator_of_notMem hcu]
  rw [heq]
  exact hconv

#print axioms orthantCumulative_contDiff
end PrimeShifts
