module
public import MomentPrototypeCutoff
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
@[expose] public section
namespace PrimeShifts
open MeasureTheory Set Filter intervalIntegral
open scoped ContDiff Topology

/-- The smooth reciprocal prototype has logarithmically growing mass. -/
theorem prototype_integral_log_lower (R : ℝ) (hR : 8 ≤ R) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ u, 0 ≤ g u) ∧ (∀ u, u ≤ 1 ∨ R ≤ u → g u = 0) ∧
      (∀ u, 0 < u → g u ≤ 1/u) ∧
      (Real.log (R/2) - Real.log 2 ≤ ∫ u, g u) ∧
      (∫ u, u * (g u)^2) ≤ Real.log R := by
  obtain ⟨g,hg,hcompact,hnonneg,hone,hzero,hupper⟩ := prototype_smooth_truncated_reciprocal R hR
  refine ⟨g,hg,hcompact,hnonneg,hzero,hupper,?_,?_⟩
  have hInt : Integrable g := hg.continuous.integrable_of_hasCompactSupport hcompact
  have hset : (∫ u in Ioc (2:ℝ) (R/2), g u) ≤ ∫ u, g u :=
    integral_mono_measure Measure.restrict_le_self (Filter.Eventually.of_forall hnonneg) hInt
  have hint : (∫ u in Ioc (2:ℝ) (R/2), g u) = Real.log (R/2) - Real.log 2 := by
    have hab : (2:ℝ) ≤ R/2 := by linarith
    rw [← intervalIntegral.integral_of_le hab]
    have heq : (∫ u in (2:ℝ)..(R/2), g u) = ∫ u in (2:ℝ)..(R/2), u⁻¹ := by
      apply intervalIntegral.integral_congr
      intro u hu
      have hb : u ∈ Icc (2:ℝ) (R/2) := by simpa [uIcc_of_le hab] using hu
      simpa [one_div] using hone u hb.1 hb.2
    rw [heq, integral_inv_of_pos (by norm_num) (by linarith : 0 < R/2),
      Real.log_div (by linarith : R/2 ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
  · linarith
  · have hab : (1:ℝ) ≤ R := by linarith
    have hsqcomp : HasCompactSupport (fun u : ℝ => (g u)^2) := by
      have hh : HasCompactSupport (fun u : ℝ => g u * g u) := hcompact.mul_right
      simpa only [pow_two] using hh
    have hcomp : HasCompactSupport (fun u : ℝ => u*(g u)^2) := hsqcomp.mul_left
    have hgint : Integrable (fun u : ℝ => u*(g u)^2) :=
      (continuous_id.mul (hg.continuous.pow 2)).integrable_of_hasCompactSupport hcomp
    have hinv : IntegrableOn (fun u : ℝ => u⁻¹) (Ioc 1 R) := by
      have hh : IntervalIntegrable (fun u : ℝ => u⁻¹) volume 1 R :=
        intervalIntegrable_inv (fun u hu => by
          have hu' : u ∈ Icc (1:ℝ) R := by simpa [uIcc_of_le hab] using hu
          linarith [hu'.1]) continuousOn_id
      exact hh.1
    have hrestrict : (∫ u, u*(g u)^2) = ∫ u in Ioc (1:ℝ) R, u*(g u)^2 := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro u hu
      have hnot : ¬ (1 < u ∧ u ≤ R) := by simpa only [mem_Ioc] using hu
      have hz : g u = 0 := by
        apply hzero
        by_cases h : u ≤ 1
        · exact Or.inl h
        · right
          by_contra hh
          exact hnot ⟨lt_of_not_ge h, le_of_not_ge hh⟩
      simp [hz]
    rw [hrestrict]
    have hbound := setIntegral_mono_on hgint.integrableOn hinv measurableSet_Ioc (by
      intro u hu
      have hup : 0 < u := by linarith [hu.1]
      have hg0 := hnonneg u
      have hg1 := hupper u hup
      have hprod := mul_le_mul hg1 hg1 hg0 (by positivity : 0 ≤ 1/u)
      have ht := mul_le_mul_of_nonneg_left hprod hup.le
      have hident : u * (1/u * (1/u)) = u⁻¹ := by field_simp
      nlinarith)
    apply hbound.trans
    rw [← intervalIntegral.integral_of_le hab, integral_inv_of_pos (by norm_num) (by linarith : 0 < R)]
    simp

#print axioms prototype_integral_log_lower
end PrimeShifts
