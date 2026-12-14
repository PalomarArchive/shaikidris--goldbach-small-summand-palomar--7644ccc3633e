module
public import MomentConditionedUnweighted
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The exact small-radius primorial is at most a fixed power of L. -/
theorem small_radius_primorial_le_cube (L : ℝ) (hL : 1 ≤ L) :
    (primorial (smallRadiusCutoff L):ℝ) ≤ L^3 := by
  have hLpos : 0 < L := by linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hfloor : (smallRadiusCutoff L : ℝ) ≤ Real.log L := Nat.floor_le hlog
  have hlog4 : Real.log (4:ℝ) ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
    linarith
  have hpow : (4:ℝ) ^ smallRadiusCutoff L ≤ Real.exp (3 * Real.log L) := by
    have hp : (4:ℝ) ^ smallRadiusCutoff L = Real.exp ((smallRadiusCutoff L:ℝ) * Real.log 4) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0:ℝ)<4), Real.rpow_natCast]
    rw [hp]
    apply Real.exp_le_exp.mpr
    have hn : 0 ≤ (smallRadiusCutoff L:ℝ) := by positivity
    nlinarith
  have hexp : Real.exp (3 * Real.log L) = L^3 := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hLpos]
    norm_num
  have hprim : (primorial (smallRadiusCutoff L):ℝ) ≤ (4:ℝ)^smallRadiusCutoff L := by
    exact_mod_cast primorial_le_four_pow (smallRadiusCutoff L)
  exact hprim.trans (hpow.trans_eq hexp)

/-- A polynomial bound on the number of shifts gives the fixed-power loss
required by the unweighted progression transfer. -/
theorem small_radius_totient_power_budget (s a : ℕ) (L : ℝ) (J : Finset ℤ)
    (hL : 1 ≤ L) (hJ : (J.card:ℝ) ≤ L^a) :
    (J.card:ℝ)^s * (Nat.totient (primorial (smallRadiusCutoff L)):ℝ) ≤ L^(a*s+3) := by
  have hW := small_radius_primorial_le_cube L hL
  have hφ : (Nat.totient (primorial (smallRadiusCutoff L)):ℝ) ≤ (primorial (smallRadiusCutoff L):ℝ) := by
    exact_mod_cast Nat.totient_le (primorial (smallRadiusCutoff L))
  have hJpow := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ J.card) hJ s
  calc
    _ ≤ (L^a)^s * L^3 := mul_le_mul hJpow (hφ.trans hW) (by positivity) (by positivity)
    _ = L^(a*s+3) := by rw [← pow_mul, pow_add]

/-- A set of integer shifts within the small-radius interval has at most
L cubed elements, uniformly over all lists. -/
theorem small_radius_shift_card_le_cube (L : ℝ) (J : Finset ℤ) (D : ℤ)
    (hL : 3 ≤ L) (hD : 1 ≤ D) (hDL : (D:ℝ) ≤ L^2)
    (hshift : ∀ a ∈ J, |a| ≤ D) : (J.card:ℝ) ≤ L^3 := by
  have hsub : J ⊆ Finset.Icc (-D) D := by
    intro a ha
    exact Finset.mem_Icc.mpr (abs_le.mp (hshift a ha))
  have hcard : (J.card:ℤ) ≤ ((Finset.Icc (-D) D).card:ℤ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hinterval : ((Finset.Icc (-D) D).card:ℤ) = 2*D+1 := by
    have hh := Int.card_Icc_of_le (a := -D) (b := D) (by omega)
    linarith
  have hcardR : (J.card:ℝ) ≤ 2*(D:ℝ)+1 := by
    have hh : (J.card:ℤ) ≤ 2*D+1 := hcard.trans_eq hinterval
    exact_mod_cast hh
  have hprod : 0 ≤ L^2*(L-3) := mul_nonneg (sq_nonneg L) (by linarith)
  nlinarith

/-- The actual radius restriction supplies the transfer budget with no
separate assumption on the list cardinality. -/
theorem small_radius_actual_power_budget (s : ℕ) (L : ℝ) (J : Finset ℤ) (D : ℤ)
    (hL : 3 ≤ L) (hD : 1 ≤ D) (hDL : (D:ℝ) ≤ L^2)
    (hshift : ∀ a ∈ J, |a| ≤ D) :
    (J.card:ℝ)^s * (Nat.totient (primorial (smallRadiusCutoff L)):ℝ) ≤ L^(3*s+3) :=
  small_radius_totient_power_budget s 3 L J (by linarith)
    (small_radius_shift_card_le_cube L J D hL hD hDL hshift)

#print axioms small_radius_actual_power_budget

#print axioms small_radius_shift_card_le_cube
#print axioms small_radius_primorial_le_cube
#print axioms small_radius_totient_power_budget
end PrimeShifts
