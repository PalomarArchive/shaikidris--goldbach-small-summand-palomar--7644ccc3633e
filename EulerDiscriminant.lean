module
public import EulerUniformCoordinate
@[expose] public section

namespace PrimeShifts
open Finset

/-- A coordinate-indexed product of the shifts and all nonzero ordered
differences. Repeated shifts may duplicate factors. -/
noncomputable def coordinateDiscriminant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ι → ℤ) : ℤ :=
  (∏ i, h i) * ∏ ij ∈ (Finset.univ : Finset (ι × ι)).filter
    (fun ij => h ij.1 ≠ h ij.2), (h ij.1 - h ij.2)

/-- Avoiding the coordinate discriminant implies both good-prime hypotheses. -/
theorem coordinateDiscriminant_good {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ι → ℤ) (p : ℕ) (hp : ¬ (p : ℤ) ∣ coordinateDiscriminant h) :
    (∀ i, h i % (p : ℤ) ≠ 0) ∧
    (∀ i j, h i % (p : ℤ) = h j % (p : ℤ) ↔ h i = h j) := by
  classical
  constructor
  · intro i hi
    apply hp
    apply dvd_mul_of_dvd_left _ _
    exact dvd_trans (Int.dvd_iff_emod_eq_zero.mpr hi)
      (Finset.dvd_prod_of_mem h (Finset.mem_univ i))
  · intro i j
    constructor
    · intro heq
      by_contra hne
      apply hp
      apply dvd_mul_of_dvd_right _ _
      have hd : (p : ℤ) ∣ h i - h j := Int.dvd_iff_emod_eq_zero.mpr
        (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heq)
      have hm : (i, j) ∈ (Finset.univ : Finset (ι × ι)).filter
          (fun ij => h ij.1 ≠ h ij.2) := by simp [hne]
      exact dvd_trans hd (Finset.dvd_prod_of_mem (fun ij : ι × ι => h ij.1 - h ij.2) hm)
    · intro heq
      rw [heq]

/-- A single coordinate-count constant controls all local quotients outside
the coordinate discriminant. -/
theorem coordinateDiscriminant_uniform_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : Fin m → ℤ) (p : ℕ) (s : Fin m → ℂ),
      2 ≤ (p : ℝ) → ¬ (p : ℤ) ∣ coordinateDiscriminant h →
      (∀ i, 0 ≤ (s i).re) →
      let T := shiftSubsetFamily h
      let O := T.filter (fun U => ¬Even U.card)
      let E := T.filter (fun U => Even U.card)
      let z := fun i => ((p : ℝ) : ℂ) ^ (-s i)
      let Z := fun U : Finset (Fin m) => ∏ i ∈ U, z i
      ‖primeSourceFamily (residueSubsetFamily h p) z (p : ℝ) /
        localComparison O E Z (p : ℝ) - 1‖ ≤ C / (p : ℝ)^2 := by
  obtain ⟨C, hC, hc⟩ := goodPrime_uniform_coordinate_bound m
  refine ⟨C, hC, ?_⟩
  intro h p s hp hdisc hs
  obtain ⟨hnonzero, hseparate⟩ := coordinateDiscriminant_good h p hdisc
  exact hc h p s hp hnonzero hseparate hs

#print axioms coordinateDiscriminant_uniform_bound
#print axioms coordinateDiscriminant_good
end PrimeShifts
