module
public import MomentSubsetSingular
@[expose] public section
namespace PrimeShifts
open Finset

/-- Summing uniform relative subset errors yields a relative error against the
actual coefficient in (A.1). Zero class probabilities need no division. -/
theorem reduced_subset_relative_error_sum
    (J : Finset ℤ) (W j : ℕ) (b ε : ℝ) (F : Finset ℤ → ℂ)
    (hpoint : ∀ S ∈ J.powersetCard j,
      ‖F S - ((b^j * ((reducedShiftClasses W).filter
        (fun x => ∀ a ∈ S, shiftGoodInClass W x a)).card / (W.totient:ℝ) : ℝ) : ℂ)‖ ≤
      ε * (b^j * ((reducedShiftClasses W).filter
        (fun x => ∀ a ∈ S, shiftGoodInClass W x a)).card / (W.totient:ℝ))) :
    ‖(∑ S ∈ J.powersetCard j, F S) -
      (reducedClassCoefficient J W j b : ℂ)‖ ≤
      ε * reducedClassCoefficient J W j b := by
  classical
  let w : Finset ℤ → ℝ := fun S => b^j * ((reducedShiftClasses W).filter
    (fun x => ∀ a ∈ S, shiftGoodInClass W x a)).card / (W.totient:ℝ)
  have hsum : (∑ S ∈ J.powersetCard j, w S) = reducedClassCoefficient J W j b :=
    reduced_class_subset_sum_eq_coefficient J W j b
  calc
    ‖(∑ S ∈ J.powersetCard j, F S) - (reducedClassCoefficient J W j b : ℂ)‖
        = ‖∑ S ∈ J.powersetCard j, (F S - (w S : ℂ))‖ := by
          rw [← hsum]
          simp only [Complex.ofReal_sum, Finset.sum_sub_distrib]
    _ ≤ ∑ S ∈ J.powersetCard j, ‖F S - (w S : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ S ∈ J.powersetCard j, ε * w S := by
          apply Finset.sum_le_sum
          intro S hS
          exact hpoint S hS
    _ = ε * reducedClassCoefficient J W j b := by rw [← Finset.mul_sum, hsum]

#print axioms reduced_subset_relative_error_sum
end PrimeShifts
