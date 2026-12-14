module
public import MomentMixedDiagonalPhysical
public import MomentPairTranslationChain
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped SchwartzMap ContDiff Topology

/-- The diagonal mixed coefficient is the full translation chain applied to
the corresponding mixed coordinate derivatives of the same smooth test. -/
theorem marked_diagonal_kernel_eq_translations {j : ℕ}
    (F : EuclideanSpace ℝ (Fin ((1+1)+(j+j))) → ℂ)
    (W : 𝓢((Fin ((1+1)+(j+j)) → ℝ), ℂ)) (hF : ContDiff ℝ ∞ F)
    (hrep : CorrelationDampedRep F W) (a : ℤ) (f : Fin j → ℤ)
    (hf : Function.Injective f) (ha : ∀ i, f i ≠ a) :
    (∫ y, W y * repeatedCoordinateKernel
      (Fin.append (fun _ : Fin (1+1) => a) (Fin.append f f)) y) =
      pairTranslationChain (pairDerivativeChain (fun x => F (WithLp.toLp 2 x))
        (markedDiagonalPairList j)) (markedDiagonalPairList j) (fun _ => 0) := by
  rw [marked_diagonal_kernel_eq_physical F W hF hrep a f hf ha]
  let F' : (Fin ((1+1)+(j+j)) → ℝ) → ℂ := fun v => F (WithLp.toLp 2 v)
  have hs : ContDiff ℝ ∞ F' := hF.comp PiLp.contDiff_toLp
  have hrep' : fourierPhaseEval W = physicalDamp F' := by
    funext v
    exact (damped_representation_to_unit F W hrep v).symm
  exact congrFun (physicalPairOperators_separate F' W hs hrep' (markedDiagonalPairList j)) (fun _ => 0)

/-- Every pair has distinct endpoints and the marked pair list covers all
coordinates, including when the reduced list is empty. -/
theorem markedDiagonalPairList_distinct (j : ℕ) :
    ∀ p ∈ markedDiagonalPairList j, p.1 ≠ p.2 := by
  intro p hp
  simp only [markedDiagonalPairList, List.mem_cons] at hp
  rcases hp with hp | hp
  · subst p
    intro he
    have hh := (Fin.castAdd_injective (1+1) (j+j)) he
    have hv := congrArg Fin.val hh
    simp at hv
  · obtain ⟨i,hi,he⟩ := List.mem_map.mp hp
    subst p
    simp only
    intro he
    have hh := (Fin.natAdd_injective (j+j) (1+1)) he
    have hv := congrArg Fin.val hh
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    have hi := i.isLt
    omega

theorem markedDiagonalPairList_covers (j : ℕ) (q : Fin ((1+1)+(j+j))) :
    ∃ p ∈ markedDiagonalPairList j, q = p.1 ∨ q = p.2 := by
  induction q using Fin.addCases with
  | left q =>
    fin_cases q
    · refine ⟨(Fin.castAdd (j+j) (0 : Fin (1+1)),Fin.castAdd (j+j) (1 : Fin (1+1))),?_,Or.inl rfl⟩
      simp [markedDiagonalPairList]
    · refine ⟨(Fin.castAdd (j+j) (0 : Fin (1+1)),Fin.castAdd (j+j) (1 : Fin (1+1))),?_,Or.inr rfl⟩
      simp [markedDiagonalPairList]
  | right q =>
    induction q using Fin.addCases with
    | left q =>
      refine ⟨(Fin.natAdd (1+1) (Fin.castAdd j q),Fin.natAdd (1+1) (Fin.natAdd j q)),?_,Or.inl rfl⟩
      simp [markedDiagonalPairList]
    | right q =>
      refine ⟨(Fin.natAdd (1+1) (Fin.castAdd j q),Fin.natAdd (1+1) (Fin.natAdd j q)),?_,Or.inr rfl⟩
      simp [markedDiagonalPairList]

#print axioms markedDiagonalPairList_covers
#print axioms markedDiagonalPairList_distinct
#print axioms marked_diagonal_kernel_eq_translations
end PrimeShifts
