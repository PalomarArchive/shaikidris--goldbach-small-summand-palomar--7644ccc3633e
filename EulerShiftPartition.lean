module
public import EulerGoodPrime
@[expose] public section

namespace PrimeShifts
open Finset

noncomputable def shiftValues {ι : Type*} [Fintype ι] (h : ι → ℤ) : Finset ℤ :=
  Finset.univ.image h

noncomputable def coordinateShiftBlock {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ι → ℤ) (a : ℤ) : Finset ι :=
  Finset.univ.filter fun i => h i = a

noncomputable def shiftBlockFamily {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ι → ℤ) (a : ℤ) : Finset (Finset ι) :=
  (coordinateShiftBlock h a).powerset.erase ∅

/-- The paper's family of nonempty same-shift subsets is the union of the
nonempty powersets of the distinct shift blocks. -/
theorem shiftSubsetFamily_eq_biUnion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ι → ℤ) :
    shiftSubsetFamily h = (shiftValues h).biUnion (shiftBlockFamily h) := by
  classical
  ext B
  simp only [shiftSubsetFamily, mem_filter, mem_powerset, subset_univ, true_and,
    mem_biUnion, shiftValues, mem_image, mem_univ, true_and,
    shiftBlockFamily, mem_erase, coordinateShiftBlock]
  constructor
  · rintro ⟨i, hi, hsame⟩
    refine ⟨h i, ⟨i, rfl⟩, ?_, ?_⟩
    · intro hempty
      subst B
      simp at hi
    · intro j hj
      simp [hsame j hj]
  · rintro ⟨a, ⟨i, hia⟩, hne, hsub⟩
    have hb : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨j, hj⟩ := hb
    refine ⟨j, hj, ?_⟩
    intro k hk
    have hj' := (Finset.mem_filter.mp (hsub hj)).2
    have hk' := (Finset.mem_filter.mp (hsub hk)).2
    exact hk'.trans hj'.symm

/-- Distinct shifts have disjoint nonempty subset families. -/
theorem shiftBlockFamily_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ι → ℤ) {a b : ℤ} (hab : a ≠ b) :
    Disjoint (shiftBlockFamily h a) (shiftBlockFamily h b) := by
  classical
  apply Finset.disjoint_left.mpr
  intro B ha hb
  have ha' := Finset.mem_erase.mp ha
  have hb' := Finset.mem_erase.mp hb
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr ha'.1
  have hai := (Finset.mem_filter.mp ((Finset.mem_powerset.mp ha'.2) hi)).2
  have hbi := (Finset.mem_filter.mp ((Finset.mem_powerset.mp hb'.2) hi)).2
  exact hab (hai.symm.trans hbi)

/-- A product over same-shift subsets factors over distinct shift blocks. -/
theorem prod_shiftSubsetFamily_grouped {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ι → ℤ) (P : Finset ι → Prop) [DecidablePred P] (f : Finset ι → ℂ) :
    (∏ U ∈ (shiftSubsetFamily h).filter P, f U) =
      ∏ a ∈ shiftValues h, ∏ U ∈ (shiftBlockFamily h a).filter P, f U := by
  classical
  rw [shiftSubsetFamily_eq_biUnion, Finset.filter_biUnion]
  apply Finset.prod_biUnion
  intro a ha b hb hab
  exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (shiftBlockFamily_disjoint h hab)

/-- The odd/even comparison quotient is exactly the product of the comparison
quotients for each shift block. -/
theorem localComparison_shiftBlocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ι → ℤ) (z : Finset ι → ℂ) (q : ℝ) :
    localComparison ((shiftSubsetFamily h).filter (fun U => ¬Even U.card))
      ((shiftSubsetFamily h).filter (fun U => Even U.card)) z q =
      ∏ a ∈ shiftValues h,
        localComparison ((shiftBlockFamily h a).filter (fun U => ¬Even U.card))
          ((shiftBlockFamily h a).filter (fun U => Even U.card)) z q := by
  classical
  simp only [localComparison, Finset.prod_div_distrib]
  rw [prod_shiftSubsetFamily_grouped h (fun U => ¬Even U.card),
      prod_shiftSubsetFamily_grouped h (fun U => Even U.card)]

#print axioms prod_shiftSubsetFamily_grouped
#print axioms localComparison_shiftBlocks
#print axioms shiftSubsetFamily_eq_biUnion
#print axioms shiftBlockFamily_disjoint
end PrimeShifts
