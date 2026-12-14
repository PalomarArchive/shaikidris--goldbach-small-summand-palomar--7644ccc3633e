module
public import MomentConditionedFourthScale
public import MomentConditionedMixedLimit
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- A complete fixed-dimension conditioned four-block sum is bounded by
its weighted qW progression error and an explicit geometric main term. -/
theorem conditioned_four_dimension_correlation_bound
    (M j k l m : ℕ) (w χ : ℝ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y : ℝ) (b : ℕ),
      1 ≤ D → (D:ℝ) ≤ L^2 → (∀ a ∈ J, a ≠ 0 ∧ |a| ≤ D) →
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ N → 0 < Y →
      (∀ p ∈ P, p.Prime ∧ N < p) →
      let W := primorial (smallRadiusCutoff L)
      b < W → b.Coprime W →
      |∑ p ∈ fourDimensionFamily J j k l m,
        conditionedFourDimensionCorrelation M j k l m w χ L N P (Y/(Nat.totient W:ℝ)) W b p| ≤
      (J.card:ℝ)^((j+k)+(l+m)) *
        (B * conditionedMarkedProgressionError ((j+k)+(l+m)) N P Y L) +
      A * ∑ t ∈ Finset.range (((j+k)+(l+m))+1),
        (16*(J.card:ℝ)*(((W:ℝ)/(Nat.totient W:ℝ))/L))^t := by
  classical
  obtain ⟨Z,B,hB,hfour⟩ := four_conditioned_correlation_with_uniform_coefficient M j k l m w χ ρ hρ hw hwcompact hχ hcut
  obtain ⟨A,hA,hint⟩ := repeatedCoordinateKernel_uniform_integral_bound volume Z
  refine ⟨A+1,B,by linarith,hB,?_⟩
  filter_upwards [hfour 1 (by norm_num), eventually_gt_atTop (0:ℝ)] with L hf hL
  intro J D N P Y b hD hDle hshift hN hY hP
  dsimp only
  intro hb hbc
  let W := primorial (smallRadiusCutoff L)
  let Q := fourDimensionFamily J j k l m
  let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
  let E : ℝ := conditionedMarkedProgressionError ((j+k)+(l+m)) N P Y L
  let scale : (Finset ℤ × Finset ℤ) × (Finset ℤ × Finset ℤ) → ℝ := fun p =>
    ‖(L:ℂ)^(-((shiftValues (fourDimensionShift j k l m p)).card:ℤ)) *
      ((W:ℂ)/(Nat.totient W:ℂ)) ^ (shiftValues (fourDimensionShift j k l m p)).card‖
  have hW : 0 < W := primorial_pos _
  have hφ : 0 < (Nat.totient W:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW
  have hE : 0 ≤ E := by
    dsimp [E,conditionedMarkedProgressionError]
    apply div_nonneg _ (div_nonneg hY.le hφ.le)
    exact Finset.sum_nonneg (fun q hq => mul_nonneg (by positivity) (maxReducedProgressionError_nonneg P Y _))
  have hpoint : ∀ p ∈ Q,
      |conditionedFourDimensionCorrelation M j k l m w χ L N P (Y/(Nat.totient W:ℝ)) W b p| ≤
        B*E + (A+1)*scale p := by
    intro p hp
    have ⟨hpJ,_,_,_,_⟩ := four_dimension_family_facts J j k l m p hp
    have ⟨hv,_⟩ := four_dimension_family_shift_union J j k l m p hp
    have ⟨hl,hr⟩ := Finset.mem_product.mp hpJ
    have ⟨ha,hb'⟩ := Finset.mem_product.mp hl
    have ⟨hc,hd⟩ := Finset.mem_product.mp hr
    have hu : fourSubsetUnion p ⊆ J :=
      Finset.union_subset (Finset.union_subset (Finset.mem_powerset.mp ha) (Finset.mem_powerset.mp hb'))
        (Finset.union_subset (Finset.mem_powerset.mp hc) (Finset.mem_powerset.mp hd))
    have hmem : ∀ i, fourDimensionShift j k l m p i ∈ J := by
      intro i
      apply hu
      rw [← hv]
      simp only [shiftValues, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨i,rfl⟩
    have hh := hf (fourDimensionShift j k l m p) D N P Y b hD hDle
      (fun i => (hshift _ (hmem i)).1) (fun i => (hshift _ (hmem i)).2) hN hY hP hb hbc
    let main : ℂ := ((L:ℂ)^(-((shiftValues (fourDimensionShift j k l m p)).card:ℤ)) *
      ((W:ℂ)/(Nat.totient W:ℂ)) ^ (shiftValues (fourDimensionShift j k l m p)).card) *
      ∫ y, Z y * repeatedCoordinateKernel (fourDimensionShift j k l m p) y
    have hm : |main.re| ≤ scale p * A := by
      calc
        _ ≤ ‖main‖ := Complex.abs_re_le_norm main
        _ = scale p * ‖∫ y, Z y * repeatedCoordinateKernel (fourDimensionShift j k l m p) y‖ := by simp [main,scale,norm_mul]
        _ ≤ scale p * A := mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (hint _)) (norm_nonneg _)
    have hh' : |conditionedFourDimensionCorrelation M j k l m w χ L N P (Y/(Nat.totient W:ℝ)) W b p - main.re| ≤
        B*E + scale p := by
      simpa only [conditionedFourDimensionCorrelation,E,conditionedMarkedProgressionError,main,scale,W, mul_one, mul_div_assoc] using hh
    have ht : |conditionedFourDimensionCorrelation M j k l m w χ L N P (Y/(Nat.totient W:ℝ)) W b p| ≤
        |conditionedFourDimensionCorrelation M j k l m w χ L N P (Y/(Nat.totient W:ℝ)) W b p - main.re| + |main.re| := by
      have h := abs_add_le (conditionedFourDimensionCorrelation M j k l m w χ L N P (Y/(Nat.totient W:ℝ)) W b p - main.re) main.re
      simpa using h
    linarith
  have hs := conditioned_four_dimension_scale_sum L W J j k l m hL hW
  have hcard : (Q.card:ℝ) ≤ (J.card:ℝ)^((j+k)+(l+m)) := by
    exact_mod_cast four_dimension_family_card_le J j k l m
  calc
    _ ≤ ∑ p ∈ Q, |conditionedFourDimensionCorrelation M j k l m w χ L N P (Y/(Nat.totient W:ℝ)) W b p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ Q, (B*E + (A+1)*scale p) := Finset.sum_le_sum hpoint
    _ = (Q.card:ℝ)*(B*E) + (A+1)*∑ p ∈ Q, scale p := by simp [Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ (J.card:ℝ)^((j+k)+(l+m))*(B*E) + (A+1)*∑ t ∈ Finset.range (((j+k)+(l+m))+1), (16*(J.card:ℝ)*d)^t := by
      exact add_le_add (mul_le_mul_of_nonneg_right hcard (mul_nonneg hB hE))
        (mul_le_mul_of_nonneg_left hs (by linarith))
    _ = _ := rfl

#print axioms conditioned_four_dimension_correlation_bound
end PrimeShifts
