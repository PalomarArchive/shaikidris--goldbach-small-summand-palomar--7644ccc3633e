module
public import MomentMarkedCoefficient
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- Every (j+1)-subset is counted once per choice of marked member. -/
theorem marked_erase_choose_sum (J : Finset ℤ) (j : ℕ) :
    (∑ a ∈ J, (((J.erase a).card.choose j:ℕ):ℝ)) =
      (j+1:ℝ) * ((J.card.choose (j+1):ℕ):ℝ) := by
  have h := marked_subset_sum_reindex J j (fun _ => (1:ℝ))
  simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, mul_one] using h

#print axioms marked_erase_choose_sum
end GoldbachEvenClasses
