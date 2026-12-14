module
public import MomentCoordinateSmooth
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section
namespace PrimeShifts
open MeasureTheory Set Filter intervalIntegral
open scoped Topology ContDiff

/-- A continuous integrable function's upper-tail integral differentiates to
minus its integrand. This is the one-coordinate fundamental theorem used
when differentiating cumulative orthant tests. -/
theorem upper_tail_hasDerivAt (g : ℝ → ℝ) (hg : Continuous g)
    (hgi : Integrable g) (a : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ x in Set.Ici t, g x) (-g a) a := by
  have htail (t : ℝ) : (∫ x in Set.Ici t, g x) =
      (∫ x in Set.Ici (0:ℝ), g x) - ∫ x in (0:ℝ)..t, g x := by
    have h := intervalIntegral.integral_Ici_sub_Ici' (μ := volume)
      (hgi.integrableOn : IntegrableOn g (Set.Ici (0:ℝ))) (hgi.integrableOn : IntegrableOn g (Set.Ici t))
    linarith
  have hi := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 a)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hh := (hasDerivAt_const a (∫ x in Set.Ici (0:ℝ), g x)).sub hi
  have heq : (fun t : ℝ => ∫ x in Set.Ici t, g x) =
      (fun t : ℝ => (∫ x in Set.Ici (0:ℝ), g x) - ∫ x in (0:ℝ)..t, g x) := funext htail
  rw [heq]
  convert hh using 1 <;> simp

/-- In one coordinate the canonical orthant cumulative integral is the
ordinary upper-tail integral. -/
theorem orthantCumulative_fin_one_eq_tail (g : ℝ → ℝ) (t : ℝ) :
    orthantCumulative (fun u : Fin 1 → ℝ => g (u 0)) (fun _ => t) =
      ∫ x in Set.Ici t, g x := by
  classical
  unfold orthantCumulative
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have hm := (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).symm
  rw [← hm.integral_comp e.symm.measurableEmbedding]
  rw [← MeasureTheory.integral_indicator measurableSet_Ici]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  simp [e, Set.indicator_apply, Set.mem_Ici]

/-- The one-coordinate canonical cumulative test differentiates to minus
the underlying integrand. -/
theorem orthantCumulative_fin_one_deriv (g : ℝ → ℝ) (hg : Continuous g)
    (hgi : Integrable g) (t : ℝ) :
    HasDerivAt (fun s : ℝ => orthantCumulative (fun u : Fin 1 → ℝ => g (u 0)) (fun _ => s))
      (-g t) t := by
  have he : (fun s : ℝ => orthantCumulative (fun u : Fin 1 → ℝ => g (u 0)) (fun _ => s)) =
      (fun s : ℝ => ∫ x in Set.Ici s, g x) := funext (orthantCumulative_fin_one_eq_tail g)
  rw [he]
  exact upper_tail_hasDerivAt g hg hgi t

/-- The derivative of the actual one-coordinate truncated cumulative test
is its signed cutoff-density integrand. -/
theorem canonical_one_cumulative_deriv (M : ℕ) (hM : 1 ≤ M) (w χ : ℝ → ℝ)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => orthantCumulative (lightTruncatedSimplexIntegrand M 1 w χ) (fun _ => s))
      (χ t * w t) t := by
  let g : ℝ → ℝ := fun x => -χ x * w x
  have hg : Continuous g := hχ.continuous.neg.mul hw.continuous
  have hgc : HasCompactSupport g := hwcompact.mul_left
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgc
  have he : lightTruncatedSimplexIntegrand M 1 w χ = (fun u : Fin 1 → ℝ => g (u 0)) := by
    funext u
    simp [lightTruncatedSimplexIntegrand, hM, g, Fin.sum_univ_one, Fin.prod_univ_one]
  rw [he]
  convert orthantCumulative_fin_one_deriv g hg hgi t using 1 <;> simp [g]

#print axioms canonical_one_cumulative_deriv

#print axioms orthantCumulative_fin_one_eq_tail
#print axioms orthantCumulative_fin_one_deriv

#print axioms upper_tail_hasDerivAt
end PrimeShifts
