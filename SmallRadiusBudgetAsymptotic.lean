module
public import SmallRadiusSharpBudget
public import PrimorialManuscriptCutoff
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- If R/L diverges, the draft's radius-dependent list budget gives a
uniform O(L) bound on truncated shift weights, including the empty list. -/
theorem radius_dependent_weight_budget_eventually (C : ℝ) (hC : 0 ≤ C)
    (R : ℝ → ℕ) (hR : Tendsto (fun L : ℝ => (R L:ℝ)/L) atTop atTop) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ L : ℝ in atTop, ∀ (K : ℕ) (H : Finset ℤ),
      (∀ h ∈ H, h ≠ 0 ∧ h.natAbs ≤ R L) →
      (H.card:ℝ) ≤ C*L / Real.log (Real.log ((R L:ℝ)/L)) →
      (∑ h ∈ H, truncatedShiftWeight K h) ≤ A*(6*C+2)*L := by
  obtain ⟨A,hA,hbound⟩ := radius_dependent_shift_weight_budget
  refine ⟨A,hA,?_⟩
  have hlog := Real.tendsto_log_atTop.comp hR
  have hdouble := Real.tendsto_log_atTop.comp hlog
  filter_upwards [hR.eventually_ge_atTop 1,hlog.eventually_ge_atTop 1,
    hdouble.eventually_ge_atTop 1,hdouble.eventually_ge_atTop C,
    eventually_ge_atTop (1:ℝ)] with L hr hl hd hCdom hL
  intro K H hH hbudget
  have hLpos : 0 < L := by linarith
  have hLR : L ≤ (R L:ℝ) := (one_le_div hLpos).mp hr
  by_cases hne : H.Nonempty
  · exact hbound L C K (R L) H hLpos hLR hC hne hH hl hd hCdom hbudget
  · have he : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst H
    simp only [Finset.sum_empty]
    positivity

/-- In the divergent-radius regime, the manuscript-style list budget
selects at least half the reduced classes uniformly over all lists. -/
theorem radius_dependent_half_classes_eventually (C : ℝ) (hC : 0 ≤ C)
    (R : ℝ → ℕ) (hR : Tendsto (fun L : ℝ => (R L:ℝ)/L) atTop atTop) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
      (∀ h ∈ H, h ≠ 0 ∧ h.natAbs ≤ R L) →
      (H.card:ℝ) ≤ C*L / Real.log (Real.log ((R L:ℝ)/L)) →
      ((reducedShiftClasses (primorial (smallRadiusCutoff L))).card:ℝ) ≤
        2*((selectedShiftClasses H L C₀).card:ℝ) := by
  obtain ⟨A,hA,hweight⟩ := radius_dependent_weight_budget_eventually C hC R hR
  let C₀ : ℝ := 4*A*(6*C+2)+1
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨C₀,hC₀,?_⟩
  filter_upwards [hweight,smallRadiusCutoff_tendsto.eventually_ge_atTop 2,
    eventually_ge_atTop (1:ℝ)] with L hw hK hL
  intro H hH hbudget
  apply selected_half_of_truncated_weight_sum H L C₀ (by linarith) hC₀ hK
  have hh := hw (smallRadiusCutoff L) H hH hbudget
  have hcompare : A*(6*C+2)*L ≤ C₀*L/4 := by dsimp [C₀]; nlinarith
  exact hh.trans hcompare

/-- For radius bounded by a fixed multiple of L, at least half the
classes are selected for any nonzero shift list in that radius. -/
theorem bounded_radius_half_classes_eventually (B : ℝ) (hB : 0 ≤ B) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ L : ℝ in atTop, ∀ (R : ℕ) (H : Finset ℤ),
      (R:ℝ) ≤ B*L → (∀ h ∈ H, h ≠ 0 ∧ h.natAbs ≤ R) →
      ((reducedShiftClasses (primorial (smallRadiusCutoff L))).card:ℝ) ≤
        2*((selectedShiftClasses H L C₀).card:ℝ) := by
  obtain ⟨A,hA,hweight⟩ := truncated_shift_weight_sum_linear_radius
  let C₀ : ℝ := 4*A*B+1
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨C₀,hC₀,?_⟩
  filter_upwards [smallRadiusCutoff_tendsto.eventually_ge_atTop 2,
    eventually_ge_atTop (1:ℝ)] with L hK hL
  intro R H hR hH
  apply selected_half_of_truncated_weight_sum H L C₀ (by linarith) hC₀ hK
  have hh := hweight (smallRadiusCutoff L) R H hH
  have hscale := mul_le_mul_of_nonneg_left hR hA.le
  have hcompare : A*(R:ℝ) ≤ C₀*L/4 := by dsimp [C₀]; nlinarith
  exact hh.trans hcompare

#print axioms bounded_radius_half_classes_eventually
#print axioms radius_dependent_half_classes_eventually
#print axioms radius_dependent_weight_budget_eventually
end PrimeShifts
