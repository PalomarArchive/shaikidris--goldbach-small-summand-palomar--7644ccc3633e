module
public import Goldbach.IntegerEulerProduct
@[expose] public section

namespace GoldbachEvenClasses
open Finset PrimeShifts

theorem integerTupleDensity_empty {m : ℕ} (h : Fin m → ℤ) (p : ℕ) :
    integerTupleDensity h (primeDivisorTuple p ∅) = 1 := by
  classical
  have hmod : correlationModulus (primeDivisorTuple p (∅ : Finset (Fin m))) = 1 := by
    apply Nat.dvd_antisymm
    · apply Finset.lcm_dvd
      intro i _
      simp [primeDivisorTuple]
    · exact one_dvd _
  unfold integerTupleDensity
  rw [hmod]
  have hex : ∃ a : ℕ, a < 1 ∧ correlationCompatible h (primeDivisorTuple p ∅) a := by
    refine ⟨0, by omega, ?_⟩
    intro i
    simp [primeDivisorTuple]
  simp only [hex, ↓reduceIte]
  norm_num

/-- The actual integer-source density summed over the subsets of coordinates
at one prime, with the signed prime-power weights used in Fourier space. -/
noncomputable def integerLocalDensitySum {m : ℕ} (h : Fin m → ℤ) (p : ℕ)
    (s : Fin m → ℂ) : ℂ :=
  ∑ B ∈ (Finset.univ : Finset (Fin m)).powerset,
    (-1 : ℂ)^B.card * ((p : ℝ) : ℂ)^(-(∑ i ∈ B, s i)) *
      (integerTupleDensity h (primeDivisorTuple p B) : ℂ)

/-- The finite sum of the actual prime-local tuple densities is exactly the
Euler source factor used in the Fourier product. -/
theorem integerLocalDensitySum_eq_source {m : ℕ} (h : Fin m → ℤ) (p : ℕ)
    (hp : p.Prime) (s : Fin m → ℂ) :
    integerLocalDensitySum h p s = integerSourceFactor m h p s := by
  classical
  let U := (Finset.univ : Finset (Fin m)).powerset
  let E := U.erase ∅
  let R := shiftSubsetFamily (fun i => h i % (p:ℤ))
  let weight := fun B : Finset (Fin m) =>
    (-1 : ℂ)^B.card * ((p : ℝ) : ℂ)^(-(∑ i ∈ B, s i))
  let f := fun B : Finset (Fin m) => weight B * (integerTupleDensity h (primeDivisorTuple p B) : ℂ)
  have hempty : f ∅ = 1 := by simp [f, weight, integerTupleDensity_empty]
  have hne (B : Finset (Fin m)) (hB : B ≠ ∅) :
      f B = if B ∈ R then weight B / (((p:ℝ):ℂ)) else 0 := by
    have hnon : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB
    have hd := integer_tuple_density_prime h p hp B hnon
    by_cases hBR : B ∈ R
    · have hBR' : B ∈ shiftSubsetFamily (fun i => h i % (p:ℤ)) := hBR
      simp only [hBR', ↓reduceIte] at hd
      simp only [hBR, ↓reduceIte]
      dsimp only [f]
      rw [hd]
      push_cast
      ring
    · have hBR' : B ∉ shiftSubsetFamily (fun i => h i % (p:ℤ)) := hBR
      simp only [hBR', ↓reduceIte] at hd
      simp [f, hd, hBR]
  have hsub : R ⊆ E := by
    intro B hBR
    have hB : B.Nonempty := by
      have ha : ∃ i ∈ B, ∀ j ∈ B, h j % (p:ℤ) = h i % (p:ℤ) := by
        simpa [R, shiftSubsetFamily] using hBR
      obtain ⟨i, hi, _⟩ := ha
      exact ⟨i, hi⟩
    apply Finset.mem_erase.mpr
    exact ⟨hB.ne_empty, by simp [U]⟩
  have hrest : (∑ B ∈ E, f B) = (∑ B ∈ R, weight B) / (((p:ℝ):ℂ)) := by
    calc
      _ = ∑ B ∈ R, f B := by
        symm
        apply Finset.sum_subset hsub
        intro B hBE hBR
        have hBne := (Finset.mem_erase.mp hBE).1
        rw [hne B hBne]
        simp [hBR]
      _ = ∑ B ∈ R, weight B / (((p:ℝ):ℂ)) := by
        apply Finset.sum_congr rfl
        intro B hBR
        have hBne := (Finset.mem_erase.mp (hsub hBR)).1
        rw [hne B hBne]
        simp [hBR]
      _ = _ := by rw [Finset.sum_div]
  have hsplit := Finset.sum_erase_add (s := U) (f := f) (a := ∅) (by simp [U])
  change (∑ B ∈ E, f B) + f ∅ = (∑ B ∈ U, f B) at hsplit
  unfold integerLocalDensitySum integerSourceFactor
  change (∑ B ∈ U, f B) = 1 + (∑ B ∈ R, weight B) / (((p:ℝ):ℂ))
  rw [← hsplit, hrest, hempty]
  ring

#print axioms integerLocalDensitySum_eq_source
end GoldbachEvenClasses
