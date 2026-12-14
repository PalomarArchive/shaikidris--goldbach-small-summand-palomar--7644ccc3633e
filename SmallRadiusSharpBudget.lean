module
public import SmallRadiusBudgetBridge
public import PrimeShifts.AsymptoticInversion
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The radius-dependent list budget bounds the logarithmic factor in the
Hölder estimate, including the loss from lists much smaller than L. -/
theorem radius_dependent_log_budget (L R k C : ℝ)
    (hL : 0 < L) (hLR : L ≤ R) (hk : 0 < k) (hkL : k ≤ L) (hC : 0 ≤ C)
    (hlog : 1 ≤ Real.log (R/L)) (hloglog : 1 ≤ Real.log (Real.log (R/L)))
    (hbudget : k ≤ C*L / Real.log (Real.log (R/L))) :
    k * Real.log (Real.log ((2*R)/k)+4) ≤ (6*C+2)*L := by
  let u := R/L
  let g := Real.log (Real.log u)
  have hR : 0 < R := by linarith
  have hu : 0 < u := by dsimp [u]; positivity
  have hlogu : 1 ≤ Real.log u := hlog
  have hg : 1 ≤ g := hloglog
  have hgpos : 0 < g := by linarith
  have h2RL : (2*R)/L = 2*u := by dsimp [u]; ring
  have hinner : 1 ≤ Real.log ((2*R)/L) := by
    have hh := Real.log_le_log hu (show u ≤ 2*u by linarith)
    rw [h2RL]
    linarith
  have hdouble : Real.log (Real.log ((2*R)/L)) ≤ 2*g := by
    rw [h2RL]
    exact loglog_double_le u hu hlogu hg
  have hout : Real.log (Real.log ((2*R)/L)+4) ≤ 6*g := by
    have hh := log_add_le_log_add (Real.log ((2*R)/L)) 4 hinner (by norm_num)
    linarith
  have hsplit := split_cardinality_log (2*R) L k hk hkL (by linarith)
  have hkbudget : k*g ≤ C*L := (le_div_iff₀ hgpos).mp hbudget
  have hsqrt : Real.sqrt (k*L) ≤ L := by
    have hsq : k*L ≤ L^2 := by nlinarith
    have hh := Real.sqrt_le_sqrt hsq
    simpa [Real.sqrt_sq hL.le] using hh
  have hmul := mul_le_mul_of_nonneg_left hout hk.le
  nlinarith

/-- The draft's radius-dependent budget yields a linear weight-sum
bound once the double logarithm dominates the fixed budget constant. -/
theorem radius_dependent_shift_weight_budget :
    ∃ A : ℝ, 0 < A ∧ ∀ (L C : ℝ) (K R : ℕ) (H : Finset ℤ),
      0 < L → L ≤ R → 0 ≤ C → H.Nonempty →
      (∀ h ∈ H, h ≠ 0 ∧ h.natAbs ≤ R) →
      1 ≤ Real.log ((R:ℝ)/L) → 1 ≤ Real.log (Real.log ((R:ℝ)/L)) →
      C ≤ Real.log (Real.log ((R:ℝ)/L)) →
      (H.card:ℝ) ≤ C*L / Real.log (Real.log ((R:ℝ)/L)) →
      (∑ h ∈ H, truncatedShiftWeight K h) ≤ A*(6*C+2)*L := by
  obtain ⟨A,hA,hholder⟩ := truncated_shift_weight_sum_holder
  refine ⟨A,hA,?_⟩
  intro L C K R H hL hLR hC hne hH hlog hloglog hlarge hbudget
  have hk : (0:ℝ) < H.card := by exact_mod_cast Finset.card_pos.mpr hne
  have hg : 0 < Real.log (Real.log ((R:ℝ)/L)) := by linarith
  have hkL : (H.card:ℝ) ≤ L := by
    have hb := (le_div_iff₀ hg).mp hbudget
    have hc := mul_le_mul_of_nonneg_right hlarge hL.le
    nlinarith
  have hlogbound := radius_dependent_log_budget L R (H.card:ℝ) C hL hLR hk hkL hC hlog hloglog hbudget
  have hsum := hholder K R H hne hH
  have hmul := mul_le_mul_of_nonneg_left hlogbound hA.le
  calc
    _ ≤ (H.card:ℝ)*A*Real.log (Real.log ((2*(R:ℝ))/H.card)+4) := hsum
    _ = A*((H.card:ℝ)*Real.log (Real.log ((2*(R:ℝ))/H.card)+4)) := by ring
    _ ≤ A*((6*C+2)*L) := hmul
    _ = _ := by ring

#print axioms radius_dependent_shift_weight_budget
#print axioms radius_dependent_log_budget
end PrimeShifts
