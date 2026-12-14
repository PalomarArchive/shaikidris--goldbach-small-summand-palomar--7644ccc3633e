module
public import MomentClassAverage
public import MomentFactorial
@[expose] public section
namespace PrimeShifts
open Finset

/-- The concrete reduced-class set has exactly φ(W) elements. -/
theorem reducedShiftClasses_card (W : ℕ) : (reducedShiftClasses W).card = W.totient := by
  rw [Nat.totient_eq_card_coprime]
  unfold reducedShiftClasses
  congr 1
  ext x
  simp only [Nat.coprime_comm]

/-- Coefficient a_j from (A.1) for signed shifts and reduced classes. -/
noncomputable def reducedClassCoefficient (J : Finset ℤ) (W j : ℕ) (b : ℝ) : ℝ :=
  b^j * (∑ x ∈ reducedShiftClasses W,
    (Nat.choose ((J.filter (shiftGoodInClass W x)).card) j : ℝ)) / W.totient

/-- The literal reduced-class coefficients obey all of (A.2), with no
hypothesis excluding collisions or congruence obstructions. -/
theorem reduced_class_coefficients_bounds (J : Finset ℤ) (W : ℕ) (b : ℝ)
    (hW : 0 < W) (hb : 0 ≤ b) :
    reducedClassCoefficient J W 0 b = 1 ∧
    (∀ j, ((j+1:ℕ):ℝ) * reducedClassCoefficient J W (j+1) b ≤
      ((J.card:ℝ)*b) * reducedClassCoefficient J W j b) ∧
    (∀ j, 0 ≤ reducedClassCoefficient J W j b ∧
      reducedClassCoefficient J W j b ≤ ((J.card:ℝ)*b)^j / (Nat.factorial j:ℝ)) := by
  classical
  let C := reducedShiftClasses W
  let weight : ℕ → ℝ := fun _ => (W.totient:ℝ)⁻¹
  let count : ℕ → ℕ := fun x => (J.filter (shiftGoodInClass W x)).card
  have hφ : 0 < (W.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW
  have hw : ∀ x ∈ C, 0 ≤ weight x := by intro x hx; dsimp [weight]; positivity
  have hn : ∑ x ∈ C, weight x = 1 := by
    simp only [weight, Finset.sum_const, nsmul_eq_mul]
    dsimp [C]
    rw [reducedShiftClasses_card]
    field_simp
  have hk : ∀ x ∈ C, count x ≤ J.card := by
    intro x hx
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have heq (j : ℕ) : reducedClassCoefficient J W j b =
      b^j * ∑ x ∈ C, weight x * (Nat.choose (count x) j : ℝ) := by
    unfold reducedClassCoefficient
    dsimp [weight,count,C]
    rw [← Finset.mul_sum]
    ring
  constructor
  · rw [heq]
    simpa using hn
  constructor
  · intro j
    rw [heq,heq]
    exact moment_coefficient_recurrence C weight count J.card j b hw hb hk
  · intro j
    rw [heq]
    exact binomial_moment_factorial_bound C weight count J.card b hw hb hk hn j

/-- The normalized weighted count of admissible j-subsets is exactly the
coefficient that satisfies the recurrence and factorial estimate above. -/
theorem reduced_class_subset_sum_eq_coefficient (J : Finset ℤ) (W j : ℕ) (b : ℝ) :
    (∑ S ∈ J.powersetCard j,
      b^j * ((reducedShiftClasses W).filter (fun x => ∀ h ∈ S, shiftGoodInClass W x h)).card / (W.totient:ℝ)) =
    reducedClassCoefficient J W j b := by
  exact reduced_class_subset_binomial_identity J W j b

#print axioms reduced_class_subset_sum_eq_coefficient
#print axioms reducedShiftClasses_card
#print axioms reduced_class_coefficients_bounds
end PrimeShifts
