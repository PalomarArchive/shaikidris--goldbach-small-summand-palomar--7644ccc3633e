module
public import Goldbach.PrimorialDensityLimit
@[expose] public section
namespace GoldbachEvenClasses
open Filter PrimeShifts
open scoped Topology

/-- Ceiling padding has asymptotic density alpha whenever the positive density
parameter tends to zero. -/
theorem ceil_padding_density_tendsto (alpha : ℝ) (halpha : 0 ≤ alpha)
    (d : ℝ → ℝ) (hpos : ∀ᶠ L : ℝ in atTop, 0 < d L)
    (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun L : ℝ => (⌈alpha / d L⌉₊ : ℝ) * d L) atTop (𝓝 alpha) := by
  have herr : Tendsto (fun L : ℝ => (⌈alpha / d L⌉₊ : ℝ) * d L - alpha) atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ hd
    · filter_upwards [hpos] with L hL
      have hlo := mul_le_mul_of_nonneg_right (Nat.le_ceil (alpha / d L)) hL.le
      have heq : alpha / d L * d L = alpha := div_mul_cancel₀ alpha (ne_of_gt hL)
      linarith
    · filter_upwards [hpos] with L hL
      have hh : (⌈alpha / d L⌉₊ : ℝ) < alpha / d L + 1 :=
        Nat.ceil_lt_add_one (div_nonneg halpha hL.le)
      have hh' := mul_le_mul_of_nonneg_right hh.le hL.le
      have heq : alpha / d L * d L = alpha := div_mul_cancel₀ alpha (ne_of_gt hL)
      nlinarith
  have hsum := herr.add (tendsto_const_nhds (x := alpha))
  simpa only [sub_add_cancel,zero_add] using hsum

/-- The manuscript's chosen padded cardinality has normalized density
alpha = 4(C+1). -/
theorem manuscript_padding_density_tendsto (C : ℝ) (hC : 0 ≤ C) :
    Tendsto (fun L : ℝ =>
      let W := primorial (smallRadiusCutoff L)
      let d : ℝ := ((W:ℝ)/(W.totient:ℝ))/L
      (⌈4*(C+1)/d⌉₊:ℝ)*d) atTop (𝓝 (4*(C+1))) := by
  apply ceil_padding_density_tendsto (4*(C+1)) (by positivity)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    have hW : 0 < primorial (smallRadiusCutoff L) := primorial_pos _
    have hφ : 0 < (Nat.totient (primorial (smallRadiusCutoff L)):ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hW
    positivity
  · exact manuscript_class_density_tendsto_zero

#print axioms ceil_padding_density_tendsto
#print axioms manuscript_padding_density_tendsto
end GoldbachEvenClasses
