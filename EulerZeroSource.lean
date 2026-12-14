module
public import EulerZeroComparison
@[expose] public section

namespace PrimeShifts
open Finset

/-- The nonzero residue values occupied by the coordinate shifts. -/
noncomputable def occupiedNonzeroResidues {ι : Type*} [Fintype ι] (h : ι → ℤ) (p : ℕ) : Finset ℤ :=
  (shiftValues (fun i => h i % (p : ℤ))).erase 0

/-- Allowed subsets partition into the occupied nonzero residue blocks. -/
theorem residueSubsetFamily_eq_biUnion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ι → ℤ) (p : ℕ) :
    residueSubsetFamily h p = (occupiedNonzeroResidues h p).biUnion
      (shiftBlockFamily (fun i => h i % (p : ℤ))) := by
  classical
  ext B
  simp only [residueSubsetFamily, mem_filter, mem_powerset, subset_univ, true_and,
    mem_biUnion, occupiedNonzeroResidues, mem_erase, shiftValues, mem_image,
    mem_univ, true_and, shiftBlockFamily, coordinateShiftBlock]
  constructor
  · rintro ⟨i, hi, hnonzero, hsame⟩
    refine ⟨h i % (p : ℤ), ⟨hnonzero, ⟨i, rfl⟩⟩, ?_, ?_⟩
    · intro he; subst B; simp at hi
    · intro j hj
      exact mem_filter.mpr ⟨mem_univ j, hsame j hj⟩
  · rintro ⟨a, ⟨hnonzero, ⟨i, hia⟩⟩, hBne, hsub⟩
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hBne
    have hj' := (mem_filter.mp (hsub hj)).2
    refine ⟨j, hj, ?_, ?_⟩
    · rw [hj']; exact hnonzero
    · intro k hk
      exact ((mem_filter.mp (hsub hk)).2).trans hj'.symm

/-- At zero, the signed allowed-subset sum is minus the number of occupied
nonzero residues, including collision and zero-factor cases. -/
theorem residueSubsetFamily_zero_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ι → ℤ) (p : ℕ) :
    (∑ U ∈ residueSubsetFamily h p, (-1 : ℂ)^U.card) =
      -((occupiedNonzeroResidues h p).card : ℂ) := by
  classical
  rw [residueSubsetFamily_eq_biUnion]
  rw [Finset.sum_biUnion]
  · calc
      _ = ∑ _a ∈ occupiedNonzeroResidues h p, (-1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro a ha
        have ha' := (mem_erase.mp ha).2
        obtain ⟨i, hi, hia⟩ := mem_image.mp ha'
        have hblock : (coordinateShiftBlock (fun i => h i % (p : ℤ)) a).Nonempty := by
          refine ⟨i, ?_⟩
          exact mem_filter.mpr ⟨mem_univ _, hia⟩
        have hh := nonemptySubsetSigns_product
          (coordinateShiftBlock (fun i => h i % (p : ℤ)) a) (fun _ => (1 : ℂ))
        have hz : (∏ i ∈ coordinateShiftBlock (fun i => h i % (p : ℤ)) a,
            (1 - (1 : ℂ))) = 0 := by
          obtain ⟨j, hj⟩ := hblock
          exact Finset.prod_eq_zero hj (by simp)
        rw [hz] at hh
        simpa only [shiftBlockFamily, Finset.prod_const_one, mul_one, zero_sub] using hh
      _ = _ := by simp
  · intro a ha b hb hab
    exact shiftBlockFamily_disjoint (fun i => h i % (p : ℤ)) hab

/-- The prime-source factor at zero equals the residue-count factor of the
singular series. -/
theorem paperSourceFactor_zero (m : ℕ) (h : Fin m → ℤ) (p : ℕ)
    (hp : 2 ≤ (p : ℝ)) :
    paperSourceFactor m h p (fun _ => 0) =
      (1 - (((occupiedNonzeroResidues h p).card : ℂ) + 1) / ((p : ℝ) : ℂ)) /
        (1 - 1 / ((p : ℝ) : ℂ)) := by
  classical
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hpc : ((p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp0)
  have hpc1 : ((p : ℝ) : ℂ) - 1 ≠ 0 := by
    exact_mod_cast (ne_of_gt hp1)
  unfold paperSourceFactor
  simp only [Finset.sum_const_zero, neg_zero, Complex.cpow_zero, mul_one]
  rw [residueSubsetFamily_zero_sum]
  field_simp
  ring

/-- Every prime quotient at zero is the usual singular-series local
factor, with the number of distinct shifts in the denominator exponent. -/
theorem paperPrimeFactor_zero (m : ℕ) (h : Fin m → ℤ) (p : ℕ) (hp : p.Prime) :
    paperPrimeFactor m h (fun _ => 0) p =
      (1 - (((occupiedNonzeroResidues h p).card : ℂ) + 1) / ((p : ℝ) : ℂ)) /
        (1 - 1 / ((p : ℝ) : ℂ)) ^ ((shiftValues h).card + 1) := by
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  simp only [paperPrimeFactor, hp, ↓reduceIte]
  rw [paperSourceFactor_zero m h p hp2, paperComparisonFactor_zero m h p hp2, pow_succ, div_div]
  congr 1
  ring

/-- The singular-series factor, extended by one to nonprime indices. -/
noncomputable def singularPrimeFactor (m : ℕ) (h : Fin m → ℤ) (p : ℕ) : ℂ :=
  if p.Prime then
    (1 - (((occupiedNonzeroResidues h p).card : ℂ) + 1) / ((p : ℝ) : ℂ)) /
      (1 - 1 / ((p : ℝ) : ℂ)) ^ ((shiftValues h).card + 1)
  else 1

/-- The entire quotient Euler product at zero is the singular-series
product, without excluding factors equal to zero. -/
theorem paperPrimeFactor_zero_eq_singular (m : ℕ) (h : Fin m → ℤ) :
    paperPrimeFactor m h (fun _ => 0) = singularPrimeFactor m h := by
  classical
  funext p
  by_cases hp : p.Prime
  · simp only [singularPrimeFactor, hp, ↓reduceIte]
    exact paperPrimeFactor_zero m h p hp
  · simp [paperPrimeFactor, singularPrimeFactor, hp]

/-- The singular series exists for every fixed finite nonzero shift list. -/
theorem singularPrimeFactor_multipliable (m : ℕ) (h : Fin m → ℤ)
    (hshift : ∀ i, h i ≠ 0) : Multipliable (singularPrimeFactor m h) := by
  rw [← paperPrimeFactor_zero_eq_singular]
  apply paperPrimeFactor_multipliable m h (fun _ => 0) hshift
  simp

#print axioms paperPrimeFactor_zero_eq_singular
#print axioms singularPrimeFactor_multipliable
#print axioms paperPrimeFactor_zero
#print axioms paperSourceFactor_zero
#print axioms residueSubsetFamily_eq_biUnion
#print axioms residueSubsetFamily_zero_sum
end PrimeShifts
