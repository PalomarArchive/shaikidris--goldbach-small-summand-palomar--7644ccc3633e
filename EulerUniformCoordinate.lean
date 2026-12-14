module
public import EulerGoodPrime
@[expose] public section

namespace PrimeShifts
open Finset

/-- Explicit coefficient in the local quadratic error. -/
noncomputable def localErrorCoefficient {ι : Type*} [DecidableEq ι]
    (T : Finset (Finset ι)) : ℝ :=
  let O := T.filter (fun U => ¬Even U.card)
  let E := T.filter (fun U => Even U.card)
  let C := (O.card : ℝ)^2 * 2^O.card +
      (E.card : ℝ)^2 * 2^E.card +
      ((O.card : ℝ) + E.card) * ((E.card : ℝ) + (E.card : ℝ)^2 * 2^E.card)
  (2 * T.card + C * 2^E.card) * 2^(O.card + E.card)

/-- Finiteness supplies a common coefficient for every subset family on
m coordinates. It is independent of the shifts, the prime, and frequencies. -/
theorem exists_coordinate_uniform_coefficient (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : Finset (Finset (Fin m)), localErrorCoefficient T ≤ C := by
  classical
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Finset (Finset (Fin m)))) localErrorCoefficient
    ⟨∅, Finset.mem_univ _⟩
  refine ⟨max 0 (localErrorCoefficient T), le_max_left _ _, ?_⟩
  intro U
  exact (hmax U (Finset.mem_univ _)).trans (le_max_right _ _)

/-- The local quotient bound is uniform over all shifts and all good primes,
with one constant depending only on the number of coordinates. -/
theorem goodPrime_uniform_coordinate_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : Fin m → ℤ) (p : ℕ) (s : Fin m → ℂ),
      2 ≤ (p : ℝ) →
      (∀ i, h i % (p : ℤ) ≠ 0) →
      (∀ i j, h i % (p : ℤ) = h j % (p : ℤ) ↔ h i = h j) →
      (∀ i, 0 ≤ (s i).re) →
      let T := shiftSubsetFamily h
      let O := T.filter (fun U => ¬Even U.card)
      let E := T.filter (fun U => Even U.card)
      let z := fun i => ((p : ℝ) : ℂ) ^ (-s i)
      let Z := fun U : Finset (Fin m) => ∏ i ∈ U, z i
      ‖primeSourceFamily (residueSubsetFamily h p) z (p : ℝ) /
        localComparison O E Z (p : ℝ) - 1‖ ≤ C / (p : ℝ)^2 := by
  obtain ⟨C, hC, hbound⟩ := exists_coordinate_uniform_coefficient m
  refine ⟨C, hC, ?_⟩
  intro h p s hp hnonzero hseparate hs
  have hr := goodPrime_factor_quotient_error h p s hp hnonzero hseparate hs
  have hb := hbound (shiftSubsetFamily h)
  dsimp [localErrorCoefficient] at hb
  exact hr.trans (div_le_div_of_nonneg_right hb (sq_nonneg _))

#print axioms exists_coordinate_uniform_coefficient
#print axioms goodPrime_uniform_coordinate_bound
end PrimeShifts
