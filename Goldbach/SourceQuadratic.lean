module
public import Goldbach.SourceFactorComparison
public import CorrelationAbsoluteLocal
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

theorem primeSourceFactor_sub_one_norm_le {m : ℕ} (h : Fin m → ℤ)
    (p : ℕ) (hp : p.Prime) (s : Fin m → ℂ) :
    ‖paperSourceFactor m h p s - 1‖ ≤ primeLocalAbsoluteSum h p s - 1 := by
  classical
  let U := (Finset.univ : Finset (Fin m)).powerset
  let E := U.erase ∅
  let f := fun B : Finset (Fin m) =>
    (-1 : ℂ)^B.card * ((p:ℝ):ℂ)^(-(∑ i ∈ B, s i)) *
      (primeTupleDensity h (primeDivisorTuple p B) : ℂ)
  have hf : f ∅ = 1 := by simp [f, primeTupleDensity_empty]
  have hsplit := Finset.sum_erase_add (s := U) (f := f) (a := ∅) (by simp [U])
  change (∑ B ∈ E, f B) + f ∅ = (∑ B ∈ U, f B) at hsplit
  have hsplitnorm := Finset.sum_erase_add (s := U) (f := fun B => ‖f B‖) (a := ∅) (by simp [U])
  change (∑ B ∈ E, ‖f B‖) + ‖f ∅‖ = (∑ B ∈ U, ‖f B‖) at hsplitnorm
  have hsource : paperSourceFactor m h p s = ∑ B ∈ U, f B := by
    rw [← primeLocalDensitySum_eq_source h p hp s]
    rfl
  have habs : primeLocalAbsoluteSum h p s = ∑ B ∈ U, ‖f B‖ := rfl
  rw [hsource, habs, ← hsplit, ← hsplitnorm, hf]
  simp only [norm_one]
  simpa using (norm_sum_le E f)

/-- Away from zero offsets, the two source factors differ by O(p⁻²)
uniformly on the closed Fourier right half-plane. -/
theorem integer_prime_source_quadratic_error {m : ℕ} (h : Fin m → ℤ)
    (p : ℕ) (hp : p.Prime) (hnonzero : ∀ i, h i % (p:ℤ) ≠ 0)
    (s : Fin m → ℂ) (hs : ∀ i, 0 ≤ (s i).re) :
    ‖integerSourceFactor m h p s - paperSourceFactor m h p s‖ ≤
      (2:ℝ)^(m+1) / (p:ℝ)^2 := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpden : 0 < (p:ℝ)-1 := by linarith
  have hpC : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hb := primeSourceFactor_sub_one_norm_le h p hp s
  have hl := primeLocalAbsoluteSum_bound h p hp s 0 (by norm_num) (by simpa using hs)
  simp only [neg_zero, Real.rpow_zero, one_div] at hl
  have hsource : ‖paperSourceFactor m h p s - 1‖ ≤ (2:ℝ)^m * ((p:ℝ)-1)⁻¹ := by linarith
  have hinv : ((p:ℝ)-1)⁻¹ ≤ 2 / p := by
    have hh : (1:ℝ) / ((p:ℝ)-1) ≤ 2 / p := by
      apply (div_le_div_iff₀ hpden hp0).2
      linarith
    simpa only [one_div] using hh
  have hfactor : integerSourceFactor m h p s - paperSourceFactor m h p s =
      -(paperSourceFactor m h p s - 1)/(p:ℂ) := by
    rw [integerSourceFactor_eq_prime_source h p hp hnonzero s]
    field_simp
    <;> ring
  calc
    _ = ‖paperSourceFactor m h p s - 1‖ / (p:ℝ) := by
      rw [hfactor, norm_div, norm_neg, Complex.norm_natCast]
    _ ≤ ((2:ℝ)^m * ((p:ℝ)-1)⁻¹) / (p:ℝ) := div_le_div_of_nonneg_right hsource hp0.le
    _ ≤ ((2:ℝ)^m * (2/(p:ℝ))) / (p:ℝ) := by gcongr
    _ = _ := by rw [pow_succ]; ring

#print axioms integer_prime_source_quadratic_error
end GoldbachEvenClasses
