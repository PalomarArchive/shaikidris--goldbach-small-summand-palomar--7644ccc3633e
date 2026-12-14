module
public import Goldbach.FourBlockBound
public import MomentConditionedFourthScale
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory PrimeShifts
open scoped Topology SchwartzMap ContDiff

/-- The fixed-dimensional four-block integer correlations sum with a bound
depending on the size of the union of the four subsets. -/
theorem integer_four_dimension_sum_bound (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M j k l m : ℕ) (w χ : ℝ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hbudget : (ρ+ρ)+(ρ+ρ) ≤ σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (D : ℤ) (b : ℕ),
      b < primorial (smallRadiusCutoff L) →
      1 ≤ D → (D:ℝ) ≤ Real.exp L → (D:ℝ) ≤ L^4 →
      (∀ a ∈ J, a ≠ 0 ∧ |a| ≤ D) →
      let W := primorial (smallRadiusCutoff L)
      let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
      |∑ p ∈ fourDimensionFamily J j k l m,
        integerFourBlock M j k l m w χ σ θ L b (fourDimensionShift j k l m p)| ≤
        C * ∑ t ∈ Finset.range (((j+k)+(l+m))+1), (16*(J.card:ℝ)*d)^t := by
  classical
  obtain ⟨C,hC,hfour⟩ := integer_four_block_uniform_scale_bound σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
    M j k l m w χ ρ hρ hw hwc hχ hcut hbudget
  refine ⟨C,hC,?_⟩
  filter_upwards [hfour,eventually_gt_atTop (0:ℝ)] with L hf hL
  intro J D b hb hD hDexp hDpow hshift
  let W := primorial (smallRadiusCutoff L)
  let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
  let Q := fourDimensionFamily J j k l m
  let scale : (Finset ℤ × Finset ℤ) × (Finset ℤ × Finset ℤ) → ℝ := fun p =>
    ‖(L:ℂ)^(-((shiftValues (fourDimensionShift j k l m p)).card:ℤ)) *
      ((W:ℂ)/(Nat.totient W:ℂ)) ^ (shiftValues (fourDimensionShift j k l m p)).card‖
  have hpoint : ∀ p ∈ Q,
      |integerFourBlock M j k l m w χ σ θ L b (fourDimensionShift j k l m p)| ≤ C * scale p := by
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
    have hh := hf b (fourDimensionShift j k l m p) D hb hD hDexp hDpow
      (fun i => (hshift _ (hmem i)).1) (fun i => (hshift _ (hmem i)).2)
    simpa only [scale,W] using hh
  have hs := conditioned_four_dimension_scale_sum L W J j k l m hL (primorial_pos _)
  calc
    _ ≤ ∑ p ∈ Q, |integerFourBlock M j k l m w χ σ θ L b (fourDimensionShift j k l m p)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ Q, C * scale p := Finset.sum_le_sum hpoint
    _ = C * ∑ p ∈ Q, scale p := by rw [Finset.mul_sum]
    _ ≤ C * ∑ t ∈ Finset.range (((j+k)+(l+m))+1), (16*(J.card:ℝ)*d)^t :=
      mul_le_mul_of_nonneg_left hs hC

#print axioms integer_four_dimension_sum_bound
end GoldbachEvenClasses
