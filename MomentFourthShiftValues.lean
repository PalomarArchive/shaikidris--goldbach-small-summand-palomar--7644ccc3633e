module
public import MomentFourthExtension
public import MomentUnionScale
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory
open scoped SchwartzMap

/-- Concatenation of shift lists preserves their union of distinct values. -/
theorem shiftValues_append_union {j k : ℕ} (h : Fin j → ℤ) (g : Fin k → ℤ) :
    shiftValues (Fin.append h g) = shiftValues h ∪ shiftValues g := by
  classical
  ext a
  simp only [shiftValues, mem_image, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨i,hi⟩
    induction i using Fin.addCases with
    | left q =>
      left
      exact ⟨q,by simpa only [Fin.append_left] using hi⟩
    | right q =>
      right
      exact ⟨q,by simpa only [Fin.append_right] using hi⟩
  · rintro (⟨q,hq⟩ | ⟨q,hq⟩)
    · exact ⟨Fin.castAdd k q,by simpa only [Fin.append_left] using hq⟩
    · exact ⟨Fin.natAdd j q,by simpa only [Fin.append_right] using hq⟩

/-- The four-block tuple's distinct shifts are exactly the union of the four
source subsets, with repetitions removed. -/
theorem four_block_shiftValues_eq_union (S T U V : Finset ℤ) :
    shiftValues (Fin.append (Fin.append (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl))
      (Fin.append (U.orderEmbOfFin rfl) (V.orderEmbOfFin rfl))) =
        (S ∪ T) ∪ (U ∪ V) := by
  rw [shiftValues_append_union, paired_shiftValues_eq_union S T rfl rfl,
    paired_shiftValues_eq_union U V rfl rfl]

/-- The analytic scale for four blocks depends on the union size, not the
sum of their sizes. -/
theorem four_block_shift_scale_norm (S T U V : Finset ℤ) (L : ℝ) (hL : 0 ≤ L) :
    ‖(L:ℂ)^(-((shiftValues (Fin.append (Fin.append (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl))
      (Fin.append (U.orderEmbOfFin rfl) (V.orderEmbOfFin rfl)))).card:ℤ))‖ =
      L ^ (-(((S ∪ T) ∪ (U ∪ V)).card : ℤ)) := by
  rw [four_block_shiftValues_eq_union, norm_zpow]
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL]

/-- For a fixed Fourier weight, every repeated-shift pattern has its main
coefficient bounded by one constant times the singular series and the
correct number-of-distinct-shifts scale. -/
theorem four_block_main_term_uniform_bound {m : ℕ}
    (W : 𝓢((Fin m → ℝ), ℂ)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (h : Fin m → ℤ) (L : ℝ),
      ‖(((L:ℂ)^(-((shiftValues h).card:ℤ))) *
        (∏' p : ℕ, singularPrimeFactor m h p)) *
        ∫ y, W y * repeatedCoordinateKernel h y‖ ≤
      ‖(L:ℂ)^(-((shiftValues h).card:ℤ))‖ *
        ‖∏' p : ℕ, singularPrimeFactor m h p‖ * A := by
  obtain ⟨A,hA,hW⟩ := repeatedCoordinateKernel_uniform_integral_bound volume W
  refine ⟨A,hA,?_⟩
  intro h L
  rw [norm_mul,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact (norm_integral_le_integral_norm _).trans (hW h)

#print axioms four_block_main_term_uniform_bound

#print axioms shiftValues_append_union
#print axioms four_block_shiftValues_eq_union
#print axioms four_block_shift_scale_norm
end PrimeShifts
