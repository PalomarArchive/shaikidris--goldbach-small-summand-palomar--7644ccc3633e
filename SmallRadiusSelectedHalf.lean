module
public import SmallRadiusSelectedMoment
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Finite Markov bound: if the mean nonnegative score is at most B/2,
at least half the points have score at most B. -/
theorem finite_half_below_mean_bound {α : Type*} (C : Finset α) (f : α → ℝ)
    (B : ℝ) (hB : 0 < B) (hf : ∀ x ∈ C, 0 ≤ f x)
    (hmean : ∑ x ∈ C, f x ≤ (C.card:ℝ)*(B/2)) :
    (C.card:ℝ) ≤ 2*((C.filter (fun x => f x ≤ B)).card:ℝ) := by
  classical
  let good := C.filter (fun x => f x ≤ B)
  let bad := C.filter (fun x => ¬ f x ≤ B)
  have hcard : (good.card:ℝ)+(bad.card:ℝ) = (C.card:ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := C) (fun x => f x ≤ B)
  have hbadlo : (bad.card:ℝ)*B ≤ ∑ x ∈ bad, f x := by
    calc (bad.card:ℝ)*B = ∑ _x ∈ bad, B := by simp
      _ ≤ ∑ x ∈ bad, f x := by
        apply Finset.sum_le_sum
        intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        exact (lt_of_not_ge hx').le
  have hbadhi : ∑ x ∈ bad, f x ≤ ∑ x ∈ C, f x := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro x hx hnot
    exact hf x hx
  have hprod : 0 ≤ B*(2*(good.card:ℝ)-(C.card:ℝ)) := by nlinarith
  have : 0 ≤ 2*(good.card:ℝ)-(C.card:ℝ) := nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hprod) hB
  dsimp [good] at this
  linarith

/-- For the manuscript's selected classes, the half-density conclusion
follows from the corresponding mean surviving-shift score bound. -/
theorem selected_shift_classes_half_of_mean (H : Finset ℤ) (L C₀ : ℝ)
    (hC : 0 < C₀) (hL : 0 < L)
    (hmean : ∑ b ∈ reducedShiftClasses (primorial (smallRadiusCutoff L)),
      ((H.filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) b)).card:ℝ) *
        (((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤
      ((reducedShiftClasses (primorial (smallRadiusCutoff L))).card:ℝ)*(C₀/2)) :
    ((reducedShiftClasses (primorial (smallRadiusCutoff L))).card:ℝ) ≤
      2*((selectedShiftClasses H L C₀).card:ℝ) := by
  classical
  let W := primorial (smallRadiusCutoff L)
  let f : ℕ → ℝ := fun b => ((H.filter (shiftGoodInClass W b)).card:ℝ) * (((W:ℝ)/(Nat.totient W:ℝ))/L)
  have hf : ∀ x ∈ reducedShiftClasses W, 0 ≤ f x := by
    intro x hx
    dsimp [f]
    positivity
  have h := finite_half_below_mean_bound (reducedShiftClasses W) f C₀ hC hf hmean
  simpa only [selectedShiftClasses, W, f] using h

/-- The same bound makes the selected set nonempty for every positive cutoff. -/
theorem selected_shift_classes_nonempty_of_mean (H : Finset ℤ) (L C₀ : ℝ)
    (hC : 0 < C₀) (hL : 0 < L)
    (hmean : ∑ b ∈ reducedShiftClasses (primorial (smallRadiusCutoff L)),
      ((H.filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) b)).card:ℝ) *
        (((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤
      ((reducedShiftClasses (primorial (smallRadiusCutoff L))).card:ℝ)*(C₀/2)) :
    (selectedShiftClasses H L C₀).Nonempty := by
  have hhalf := selected_shift_classes_half_of_mean H L C₀ hC hL hmean
  have hpos : (0:ℝ) < (reducedShiftClasses (primorial (smallRadiusCutoff L))).card := by
    rw [reducedShiftClasses_card]
    exact_mod_cast Nat.totient_pos.mpr (primorial_pos _)
  apply Finset.card_pos.mp
  have hsel : (0:ℝ) < (selectedShiftClasses H L C₀).card := by linarith
  exact_mod_cast hsel

#print axioms selected_shift_classes_nonempty_of_mean
#print axioms finite_half_below_mean_bound
#print axioms selected_shift_classes_half_of_mean
end PrimeShifts
