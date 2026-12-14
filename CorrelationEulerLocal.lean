module
public import CorrelationPrimeLocal
public import EulerExceptionalProducts
@[expose] public section

namespace PrimeShifts
open Finset

/-- The actual prime-source density summed over the subsets of coordinates
at one prime, with the signed prime-power weights used in Fourier space. -/
noncomputable def primeLocalDensitySum {m : ℕ} (h : Fin m → ℤ) (p : ℕ)
    (s : Fin m → ℂ) : ℂ :=
  ∑ B ∈ (Finset.univ : Finset (Fin m)).powerset,
    (-1 : ℂ)^B.card * ((p : ℝ) : ℂ)^(-(∑ i ∈ B, s i)) *
      (primeTupleDensity h (primeDivisorTuple p B) : ℂ)

/-- The finite sum of the actual prime-local tuple densities is exactly the
Euler source factor used in the Fourier product. -/
theorem primeLocalDensitySum_eq_source {m : ℕ} (h : Fin m → ℤ) (p : ℕ)
    (hp : p.Prime) (s : Fin m → ℂ) :
    primeLocalDensitySum h p s = paperSourceFactor m h p s := by
  classical
  let U := (Finset.univ : Finset (Fin m)).powerset
  let E := U.erase ∅
  let R := residueSubsetFamily h p
  let weight := fun B : Finset (Fin m) =>
    (-1 : ℂ)^B.card * ((p : ℝ) : ℂ)^(-(∑ i ∈ B, s i))
  let f := fun B : Finset (Fin m) => weight B * (primeTupleDensity h (primeDivisorTuple p B) : ℂ)
  have hempty : f ∅ = 1 := by simp [f, weight, primeTupleDensity_empty]
  have hne (B : Finset (Fin m)) (hB : B ≠ ∅) :
      f B = if B ∈ R then weight B / (((p:ℝ):ℂ)-1) else 0 := by
    have hnon : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB
    have hd := primeTupleDensity_primeDivisorTuple h p hp B hnon
    by_cases hBR : B ∈ R
    · have hBR' : B ∈ residueSubsetFamily h p := hBR
      simp only [hBR', ↓reduceIte] at hd
      simp only [hBR, ↓reduceIte]
      dsimp only [f]
      rw [hd]
      have hp1 : 1 ≤ p := hp.one_le
      push_cast
      rw [Nat.cast_sub hp1]
      push_cast
      ring
    · have hBR' : B ∉ residueSubsetFamily h p := hBR
      simp only [hBR', ↓reduceIte] at hd
      simp [f, hd, hBR]
  have hsub : R ⊆ E := by
    intro B hBR
    have hB : B.Nonempty := by
      have ha : ∃ i ∈ B, h i % (p:ℤ) ≠ 0 ∧ ∀ j ∈ B, h j % (p:ℤ) = h i % (p:ℤ) := by
        simpa [R, residueSubsetFamily] using hBR
      obtain ⟨i, hi, _⟩ := ha
      exact ⟨i, hi⟩
    apply Finset.mem_erase.mpr
    exact ⟨hB.ne_empty, by simp [U]⟩
  have hrest : (∑ B ∈ E, f B) = (∑ B ∈ R, weight B) / (((p:ℝ):ℂ)-1) := by
    calc
      _ = ∑ B ∈ R, f B := by
        symm
        apply Finset.sum_subset hsub
        intro B hBE hBR
        have hBne := (Finset.mem_erase.mp hBE).1
        rw [hne B hBne]
        simp [hBR]
      _ = ∑ B ∈ R, weight B / (((p:ℝ):ℂ)-1) := by
        apply Finset.sum_congr rfl
        intro B hBR
        have hBne := (Finset.mem_erase.mp (hsub hBR)).1
        rw [hne B hBne]
        simp [hBR]
      _ = _ := by rw [Finset.sum_div]
  have hsplit := Finset.sum_erase_add (s := U) (f := f) (a := ∅) (by simp [U])
  change (∑ B ∈ E, f B) + f ∅ = (∑ B ∈ U, f B) at hsplit
  unfold primeLocalDensitySum paperSourceFactor
  change (∑ B ∈ U, f B) = 1 + (∑ B ∈ R, weight B) / (((p:ℝ):ℂ)-1)
  rw [← hsplit, hrest, hempty]
  ring

#print axioms primeLocalDensitySum_eq_source
end PrimeShifts
