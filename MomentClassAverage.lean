module
public import MomentPrimeMarker
@[expose] public section
namespace PrimeShifts
open Finset

/-- Selecting j shifts all good for the same class is exactly the
j-subset family of the good-shift set. -/
theorem good_shift_subsets_eq {α ξ : Type*} [DecidableEq α]
    (J : Finset α) (j : ℕ) (good : ξ → α → Prop) [DecidableRel good] (x : ξ) :
    (J.powersetCard j).filter (fun S => ∀ a ∈ S, good x a) =
      (J.filter (good x)).powersetCard j := by
  classical
  ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hsub,hcard⟩,hgood⟩
    refine ⟨?_,hcard⟩
    intro a ha
    exact Finset.mem_filter.mpr ⟨hsub ha,hgood a ha⟩
  · rintro ⟨hsub,hcard⟩
    refine ⟨⟨?_,hcard⟩,?_⟩
    · intro a ha
      exact (Finset.mem_filter.mp (hsub ha)).1
    · intro a ha
      exact (Finset.mem_filter.mp (hsub ha)).2

/-- Exact finite class/subset double count behind the coefficient a_j in
(A.1)-(A.3), valid for arbitrary real class weights. -/
theorem weighted_good_subset_double_count {α ξ : Type*} [DecidableEq α]
    (J : Finset α) (C : Finset ξ) (j : ℕ) (good : ξ → α → Prop) [DecidableRel good]
    (weight : ξ → ℝ) :
    (∑ S ∈ J.powersetCard j, ∑ x ∈ C,
      if ∀ a ∈ S, good x a then weight x else 0) =
    ∑ x ∈ C, weight x * (Nat.choose ((J.filter (good x)).card) j : ℝ) := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← Finset.sum_filter, good_shift_subsets_eq]
  simp [Finset.card_powersetCard, mul_comm]

/-- Reduced residue classes modulo W. -/
def reducedShiftClasses (W : ℕ) : Finset ℕ :=
  (range W).filter (fun x => x.Coprime W)

/-- The manuscript's simultaneous coprimality predicate for a signed shift. -/
def shiftGoodInClass (W x : ℕ) (h : ℤ) : Prop :=
  (Int.natAbs ((x:ℤ)+h)).Coprime W

instance (W x : ℕ) (h : ℤ) : Decidable (shiftGoodInClass W x h) :=
  inferInstanceAs (Decidable ((Int.natAbs ((x:ℤ)+h)).Coprime W))

/-- Exact sum of class-admissibility probabilities over j-shift subsets,
expressed as the averaged binomial coefficient in (A.1). -/
theorem reduced_class_subset_binomial_identity (J : Finset ℤ) (W j : ℕ) (b : ℝ) :
    (∑ S ∈ J.powersetCard j,
      b^j * ((reducedShiftClasses W).filter (fun x => ∀ h ∈ S, shiftGoodInClass W x h)).card / (Nat.totient W : ℝ)) =
    b^j * (∑ x ∈ reducedShiftClasses W,
      (Nat.choose ((J.filter (shiftGoodInClass W x)).card) j : ℝ)) / (Nat.totient W : ℝ) := by
  classical
  have hh := weighted_good_subset_double_count J (reducedShiftClasses W) j (shiftGoodInClass W) (fun _ => (1:ℝ))
  simp only [mul_one, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, mul_one] at hh
  simp only [← Finset.sum_div, ← Finset.mul_sum]
  rw [hh]
  simp only [one_mul]

#print axioms reduced_class_subset_binomial_identity
#print axioms good_shift_subsets_eq
#print axioms weighted_good_subset_double_count
end PrimeShifts
