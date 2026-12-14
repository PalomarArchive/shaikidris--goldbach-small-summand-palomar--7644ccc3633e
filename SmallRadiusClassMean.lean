module
public import SmallRadiusSelectedHalf
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Double counting expresses total surviving shifts over the reduced
classes as a sum of per-shift admissible-class counts. -/
theorem surviving_shift_double_count (H : Finset ℤ) (W : ℕ) :
    (∑ b ∈ reducedShiftClasses W, ((H.filter (shiftGoodInClass W b)).card:ℝ)) =
      ∑ h ∈ H, (((reducedShiftClasses W).filter (fun b => shiftGoodInClass W b h)).card:ℝ) := by
  classical
  simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]

/-- A pointwise two-shift class estimate and a bound on its shift-weight
sum imply the exact mean hypothesis for the half-class argument. -/
theorem selected_class_mean_of_shift_weights (H : Finset ℤ) (L C₀ : ℝ)
    (F : ℤ → ℝ) (hL : 0 < L) (hC : 0 < C₀)
    (hpoint : ∀ h ∈ H,
      (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) *
      ((((reducedShiftClasses (primorial (smallRadiusCutoff L))).filter
        (fun b => shiftGoodInClass (primorial (smallRadiusCutoff L)) b h)).card:ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))) ≤ 2 * F h)
    (hsum : ∑ h ∈ H, F h ≤ C₀*L/4) :
    (∑ b ∈ reducedShiftClasses (primorial (smallRadiusCutoff L)),
      ((H.filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) b)).card:ℝ) *
        (((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)) ≤
      ((reducedShiftClasses (primorial (smallRadiusCutoff L))).card:ℝ)*(C₀/2) := by
  let W := primorial (smallRadiusCutoff L)
  have hW : 0 < W := primorial_pos _
  have hphi : 0 < (Nat.totient W:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW
  have hsum' : (∑ h ∈ H,
      (((W:ℝ)/(Nat.totient W:ℝ)) *
      (((reducedShiftClasses W).filter (fun b => shiftGoodInClass W b h)).card:ℝ)/(Nat.totient W:ℝ))) ≤
      2*(∑ h ∈ H, F h) := by
    calc (∑ h ∈ H, (((W:ℝ)/(Nat.totient W:ℝ)) *
      (((reducedShiftClasses W).filter (fun b => shiftGoodInClass W b h)).card:ℝ)/(Nat.totient W:ℝ)))
        ≤ ∑ h ∈ H, 2*F h := by
          apply Finset.sum_le_sum
          intro h hh
          have hp := hpoint h hh
          dsimp [W] at *
          convert hp using 1 <;> ring
      _ = 2*(∑ h ∈ H, F h) := by rw [Finset.mul_sum]
  have hid : (∑ b ∈ reducedShiftClasses W,
      ((H.filter (shiftGoodInClass W b)).card:ℝ) * (((W:ℝ)/(Nat.totient W:ℝ))/L)) =
      ((Nat.totient W:ℝ)/L) * (∑ h ∈ H,
        (((W:ℝ)/(Nat.totient W:ℝ)) *
        (((reducedShiftClasses W).filter (fun b => shiftGoodInClass W b h)).card:ℝ)/(Nat.totient W:ℝ))) := by
    rw [← Finset.sum_mul, surviving_shift_double_count]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    field_simp [ne_of_gt hphi, ne_of_gt hL]
    <;> ring
  have hscale : 0 ≤ (Nat.totient W:ℝ)/L := by positivity
  have hb := mul_le_mul_of_nonneg_left hsum' hscale
  have hgoal : (∑ b ∈ reducedShiftClasses W,
      ((H.filter (shiftGoodInClass W b)).card:ℝ) * (((W:ℝ)/(Nat.totient W:ℝ))/L)) ≤
      (Nat.totient W:ℝ)*(C₀/2) := by
    rw [hid]
    have hh := mul_le_mul_of_nonneg_left hsum hscale
    have heq : ((Nat.totient W:ℝ)/L) * (2*(C₀*L/4)) = (Nat.totient W:ℝ)*(C₀/2) := by
      field_simp [ne_of_gt hL]
      <;> ring
    linarith
  simpa only [reducedShiftClasses_card] using hgoal

theorem selected_half_of_shift_weights (H : Finset ℤ) (L C₀ : ℝ)
    (F : ℤ → ℝ) (hL : 0 < L) (hC : 0 < C₀)
    (hpoint : ∀ h ∈ H,
      (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) *
      ((((reducedShiftClasses (primorial (smallRadiusCutoff L))).filter
        (fun b => shiftGoodInClass (primorial (smallRadiusCutoff L)) b h)).card:ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))) ≤ 2 * F h)
    (hsum : ∑ h ∈ H, F h ≤ C₀*L/4) :
    ((reducedShiftClasses (primorial (smallRadiusCutoff L))).card:ℝ) ≤
      2*((selectedShiftClasses H L C₀).card:ℝ) := by
  apply selected_shift_classes_half_of_mean H L C₀ hC hL
  exact selected_class_mean_of_shift_weights H L C₀ F hL hC hpoint hsum

#print axioms selected_half_of_shift_weights
#print axioms surviving_shift_double_count
#print axioms selected_class_mean_of_shift_weights
end PrimeShifts
