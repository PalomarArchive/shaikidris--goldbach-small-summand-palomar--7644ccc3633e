module
public import MomentClassMertens
public import EulerPrimorialTotient
public import PrimorialManuscriptCutoff
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter PrimeShifts
open scoped Topology

/-- The real primorial-to-totient ratio equals the finite Mertens product. -/
theorem primorial_totient_ratio_eq_real_product (K : ℕ) :
    (primorial K : ℝ) / (Nat.totient (primorial K) : ℝ) =
      ∏ p ∈ primeCutoff K, (p:ℝ) / ((p:ℝ)-1) := by
  classical
  have hP : (primorial K).primeFactors = primeCutoff K := by
    rw [primeFactors_primorial]
    rfl
  have hW : (primorial K : ℝ) ≠ 0 := by exact_mod_cast (primorial_ne_zero K)
  have hrQ := Nat.totient_eq_mul_prod_factors (primorial K)
  rw [hP] at hrQ
  have hr := congrArg (fun x : ℚ => (x : ℝ)) hrQ
  push_cast at hr
  have hprod : (∏ p ∈ primeCutoff K, (1 - 1 / (p : ℝ))) =
      (Nat.totient (primorial K) : ℝ) / (primorial K : ℝ) := by
    apply (eq_div_iff hW).2
    simpa [div_eq_mul_inv, mul_comm] using hr.symm
  have hinv : (∏ p ∈ primeCutoff K, (p:ℝ) / ((p:ℝ)-1)) =
      (∏ p ∈ primeCutoff K, (1 - (1:ℝ)/p))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp' : p.Prime := (Finset.mem_filter.mp hp).2
    have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp'.ne_zero
    have hp1 : (p:ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp'.ne_one)
    field_simp
  rw [hinv,hprod,inv_div]

/-- The manuscript's normalized primorial density tends to zero. -/
theorem manuscript_class_density_tendsto_zero :
    Tendsto (fun L : ℝ => ((primorial (smallRadiusCutoff L):ℝ) /
      (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := moment_primorial_density_log_bound
  have hlog : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have hmajor : Tendsto (fun L : ℝ => C * (Real.log L / L)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hlog
  apply squeeze_zero' ?_ ?_ hmajor
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    positivity
  · filter_upwards [smallRadiusCutoff_tendsto.eventually hbound,
      smallRadiusCutoff_tendsto.eventually_ge_atTop 2,
      eventually_ge_atTop (1:ℝ)] with L hKL hK hL
    have hLpos : 0 < L := by linarith
    have hfloor : (smallRadiusCutoff L:ℝ) ≤ Real.log L := Nat.floor_le (Real.log_nonneg hL)
    have hlogL : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hLpos]
    have hKpos : (0:ℝ) < smallRadiusCutoff L := by exact_mod_cast (show 0 < smallRadiusCutoff L by omega)
    have hlogK : Real.log (smallRadiusCutoff L) ≤ Real.log L :=
      Real.log_le_log hKpos (hfloor.trans hlogL)
    rw [primorial_totient_ratio_eq_real_product]
    have hle : (∏ p ∈ primeCutoff (smallRadiusCutoff L), (p:ℝ) / ((p:ℝ)-1)) ≤ C*Real.log L :=
      hKL.trans (mul_le_mul_of_nonneg_left hlogK hC.le)
    exact (div_le_div_of_nonneg_right hle hLpos.le).trans_eq (by ring)

#print axioms primorial_totient_ratio_eq_real_product
#print axioms manuscript_class_density_tendsto_zero
end GoldbachEvenClasses
