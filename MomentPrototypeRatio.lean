module
public import MomentPrototypeIntegral
@[expose] public section
namespace PrimeShifts
open MeasureTheory Filter
open scoped ContDiff Topology

/-- For every positive target the logarithmic bounds of the reciprocal
prototype force the required moment-to-mass ratio for sufficiently large R. -/
theorem reciprocal_log_ratio_eventually (Λ β : ℝ) (hβ : 0 < β) :
    ∀ᶠ R : ℝ in atTop,
      8 ≤ R ∧ 0 < Real.log (R/2) - Real.log 2 ∧
      Λ * Real.log R < (β/2) * (Real.log (R/2) - Real.log 2)^2 := by
  have ht := Real.tendsto_log_atTop.eventually_gt_atTop
    (max (4*Real.log 2 + 1) (8*Λ/β + 1))
  filter_upwards [ht, eventually_ge_atTop (8:ℝ)] with R hlog hR
  have hRpos : 0 < R := by linarith
  have h1 : 4*Real.log 2 + 1 < Real.log R := (le_max_left _ _).trans_lt hlog
  have h2 : 8*Λ/β + 1 < Real.log R := (le_max_right _ _).trans_lt hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogR : 0 < Real.log R := by linarith
  have heq : Real.log (R/2) - Real.log 2 = Real.log R - 2*Real.log 2 := by
    rw [Real.log_div (ne_of_gt hRpos) (by norm_num : (2:ℝ) ≠ 0)]
    ring
  have hhalf : Real.log R / 2 < Real.log (R/2) - Real.log 2 := by rw [heq]; linarith
  have hsq : (Real.log R / 2)^2 < (Real.log (R/2) - Real.log 2)^2 :=
    (sq_lt_sq₀ (by positivity) (by linarith)).2 hhalf
  have hfactor : 4*Λ < (β/2)*Real.log R := by
    have hh := (div_lt_iff₀ hβ).mp (show 8*Λ/β < Real.log R by linarith)
    nlinarith
  have hm := mul_lt_mul_of_pos_right hfactor (by positivity : 0 < Real.log R/4)
  have hsq' := mul_lt_mul_of_pos_left hsq (by positivity : 0 < β/2)
  refine ⟨hR, by linarith, ?_⟩
  nlinarith

/-- The constructed smooth truncated reciprocal attains the small
moment-to-mass ratio needed by the cancellation function. -/
theorem smooth_reciprocal_prototype_small_ratio (Λ β : ℝ)
    (hΛ : 0 < Λ) (hβ : 0 < β) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ u, 0 ≤ g u) ∧ (∀ u, u < 1 → g u = 0) ∧
      0 < ∫ u, g u ∧
      Λ * (∫ u, u*(g u)^2) < (β/2) * (∫ u, g u)^2 := by
  obtain ⟨R,hR,hlo,hratio⟩ := (reciprocal_log_ratio_eventually Λ β hβ).exists
  obtain ⟨g,hg,hcomp,hnn,hzero,hupper,hmass,hmoment⟩ := prototype_integral_log_lower R hR
  refine ⟨g,hg,hcomp,hnn,?_,?_,?_⟩
  · intro u hu
    exact hzero u (Or.inl hu.le)
  · exact hlo.trans_le hmass
  · have hm := mul_le_mul_of_nonneg_left hmoment hΛ.le
    have hs : (Real.log (R/2) - Real.log 2)^2 ≤ (∫ u, g u)^2 := by
      nlinarith
    have hs' := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ β/2)
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hratio hs')

#print axioms smooth_reciprocal_prototype_small_ratio
#print axioms reciprocal_log_ratio_eventually
end PrimeShifts
