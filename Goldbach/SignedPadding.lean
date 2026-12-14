module
public import Goldbach.ManuscriptPaddingRadius
public import Goldbach.IntegerConditionedRestriction
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- The natural offsets in a padded set, expressed as negative integer
shifts so that the shifted target is n-s. -/
noncomputable def signedPadding (S : Finset ℕ) : Finset ℤ :=
  S.image (fun (s : ℕ) => -(s:ℤ))

theorem signedPadding_card (S : Finset ℕ) : (signedPadding S).card = S.card := by
  classical
  unfold signedPadding
  apply Finset.card_image_iff.mpr
  intro x hx y hy heq
  exact_mod_cast neg_injective heq

theorem negative_offset_good (W b s : ℕ)
    (hunit : IsUnit ((b:ZMod W) - (s:ZMod W))) :
    shiftGoodInClass W b (-(s:ℤ)) := by
  have hunit' : IsUnit (((b:ℤ) + (-(s:ℤ)) : ℤ) : ZMod W) := by
    simpa only [Int.cast_add,Int.cast_neg,Int.cast_natCast,sub_eq_add_neg] using hunit
  rw [ZMod.coe_int_isUnit_iff_isCoprime, Int.isCoprime_iff_nat_coprime] at hunit'
  simpa [Nat.coprime_comm, shiftGoodInClass] using hunit'

/-- Unit complements and positive bounded offsets supply the good-class and
signed-radius hypotheses used by the actual moment theorem. -/
theorem signedPadding_good_and_bounded (W b : ℕ) (S : Finset ℕ) (D : ℤ)
    (hS : ∀ s ∈ S, 0 < s ∧ (s:ℤ) ≤ D ∧
      IsUnit ((b:ZMod W) - (s:ZMod W))) :
    (∀ a ∈ signedPadding S, shiftGoodInClass W b a) ∧
    (∀ a ∈ signedPadding S, a ≠ 0 ∧ |a| ≤ D) := by
  classical
  constructor
  · intro a ha
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ha
    exact negative_offset_good W b s (hS s hs).2.2
  · intro a ha
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hspos,hsD,_⟩ := hS s hs
    constructor
    · have : (s:ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hspos)
      simpa using this
    · simpa using hsD

#print axioms signedPadding_card
#print axioms negative_offset_good
#print axioms signedPadding_good_and_bounded
end GoldbachEvenClasses
