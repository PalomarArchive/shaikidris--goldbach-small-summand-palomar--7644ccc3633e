module
public import Goldbach.IntegerEulerLocal
public import EulerExceptionalProducts
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- When no offset is zero modulo p, the integer and reduced-residue
coordinate-subset families coincide. -/
theorem integer_residue_family_eq_prime {m : ℕ} (h : Fin m → ℤ) (p : ℕ)
    (hnonzero : ∀ i, h i % (p:ℤ) ≠ 0) :
    shiftSubsetFamily (fun i => h i % (p:ℤ)) = residueSubsetFamily h p := by
  classical
  ext B
  simp [shiftSubsetFamily, residueSubsetFamily, hnonzero]

/-- On such primes, the integer-source local factor is an affine transform
of the existing prime-source local factor. -/
theorem integerSourceFactor_eq_prime_source {m : ℕ} (h : Fin m → ℤ) (p : ℕ)
    (hp : p.Prime) (hnonzero : ∀ i, h i % (p:ℤ) ≠ 0) (s : Fin m → ℂ) :
    integerSourceFactor m h p s =
      1 + (((p:ℂ)-1)/(p:ℂ)) * (paperSourceFactor m h p s - 1) := by
  classical
  have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p:ℂ) - 1 ≠ 0 := by
    have hne : p ≠ 1 := hp.ne_one
    have hc : (p:ℂ) ≠ 1 := by exact_mod_cast hne
    exact sub_ne_zero.mpr hc
  unfold integerSourceFactor paperSourceFactor
  rw [integer_residue_family_eq_prime h p hnonzero]
  simp only [Complex.ofReal_natCast]
  field_simp
  <;> ring

#print axioms integer_residue_family_eq_prime
#print axioms integerSourceFactor_eq_prime_source
end GoldbachEvenClasses
