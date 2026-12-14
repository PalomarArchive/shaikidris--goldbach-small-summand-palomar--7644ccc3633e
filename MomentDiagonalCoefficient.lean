module
public import MomentSecondMomentConditional
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Duplicating a block does not change its set of shift values. -/
theorem shift_values_append_self (j : ℕ) (h : Fin j → ℤ) :
    shiftValues (Fin.append h h) = shiftValues h := by
  classical
  ext a
  simp only [shiftValues, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i,hi⟩
    revert hi
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · intro hi
      exact ⟨i, by simpa only [Fin.append_left] using hi⟩
    · intro hi
      exact ⟨i, by simpa only [Fin.append_right] using hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨Fin.castAdd j i, by simpa using hi⟩

/-- Duplicating shifts does not change any singular-series local factor. -/
theorem singular_factor_append_self (j : ℕ) (h : Fin j → ℤ) (p : ℕ) :
    singularPrimeFactor (j+j) (Fin.append h h) p = singularPrimeFactor j h p := by
  classical
  have hmod : (fun i => (Fin.append h h i) % (p:ℤ)) =
      Fin.append (fun i => h i % (p:ℤ)) (fun i => h i % (p:ℤ)) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
  have hres : occupiedNonzeroResidues (Fin.append h h) p = occupiedNonzeroResidues h p := by
    simp only [occupiedNonzeroResidues, hmod, shift_values_append_self]
  simp only [singularPrimeFactor, hres, shift_values_append_self]

/-- The diagonal of the paired-source weight is exactly the subset weight
used by the singular-series average in (A.3). -/
theorem fixed_dimension_weight_diagonal (j : ℕ) (L : ℝ) (S : Finset ℤ)
    (hs : S.card = j) :
    fixedDimensionWeight j L S S = ((L:ℂ)^j)⁻¹ *
      (∏' p : ℕ, singularPrimeFactor j (S.orderEmbOfFin hs) p) := by
  classical
  subst j
  simp only [fixedDimensionWeight, ↓reduceDIte]
  rw [paired_shiftValues_eq_union S S rfl rfl, Finset.union_self]
  have hprod : (∏' p : ℕ, singularPrimeFactor (S.card+S.card)
      (Fin.append (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)) p) =
      ∏' p : ℕ, singularPrimeFactor S.card (S.orderEmbOfFin rfl) p := by
    congr 1
    funext p
    exact singular_factor_append_self S.card (S.orderEmbOfFin rfl) p
  rw [hprod]
  simp only [zpow_neg, zpow_natCast]

#print axioms fixed_dimension_weight_diagonal
end PrimeShifts
