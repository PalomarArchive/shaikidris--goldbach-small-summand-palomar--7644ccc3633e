module
public import MomentConditionedFourthFourier
public import MomentConditionedPointBound
public import MomentFourthDimensionMain
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The sum of conditioned scales for all fixed-dimension four-block
patterns is bounded by a geometric polynomial in the class density. -/
theorem conditioned_four_dimension_scale_sum (L : ℝ) (W : ℕ) (J : Finset ℤ)
    (j k l m : ℕ) (hL : 0 < L) (hW : 0 < W) :
    let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
    (∑ p ∈ fourDimensionFamily J j k l m,
      ‖(L:ℂ)^(-((shiftValues (fourDimensionShift j k l m p)).card:ℤ)) *
        ((W:ℂ)/(Nat.totient W:ℂ)) ^ (shiftValues (fourDimensionShift j k l m p)).card‖) ≤
      ∑ t ∈ Finset.range (((j+k)+(l+m))+1), (16*(J.card:ℝ)*d)^t := by
  classical
  let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
  have hφ : 0 < (Nat.totient W:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW
  have hd : 0 < d := by dsimp [d]; positivity
  have hQ : fourDimensionFamily J j k l m ⊆
      (J.powerset.product J.powerset).product (J.powerset.product J.powerset) := by
    intro p hp
    exact (four_dimension_family_facts J j k l m p hp).1
  have hK : ∀ p ∈ fourDimensionFamily J j k l m,
      (fourSubsetUnion p).card ≤ (j+k)+(l+m) := by
    intro p hp
    exact (four_dimension_family_shift_union J j k l m p hp).2
  have hsum := four_subset_union_scale_sum_bounded J (fourDimensionFamily J j k l m)
    ((j+k)+(l+m)) hQ hK (1/d) (one_div_pos.mpr hd)
  have heq : (∑ p ∈ fourDimensionFamily J j k l m,
      ‖(L:ℂ)^(-((shiftValues (fourDimensionShift j k l m p)).card:ℤ)) *
        ((W:ℂ)/(Nat.totient W:ℂ)) ^ (shiftValues (fourDimensionShift j k l m p)).card‖) =
      ∑ p ∈ fourDimensionFamily J j k l m, (1/d)^(-((fourSubsetUnion p).card:ℤ)) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [conditioned_scale_norm L W _ hL, (four_dimension_family_shift_union J j k l m p hp).1]
    simp [d, one_div, zpow_neg, zpow_natCast, ← inv_pow]
  rw [heq]
  simpa only [d,one_div,div_eq_mul_inv,one_mul,inv_inv] using hsum

#print axioms conditioned_four_dimension_scale_sum
end PrimeShifts
