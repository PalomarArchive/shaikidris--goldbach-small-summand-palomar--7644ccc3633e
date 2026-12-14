module
public import Goldbach.ConditionedTupleDensity
public import EulerZetaScale
@[expose] public section
namespace GoldbachEvenClasses
open Finset
open PrimeShifts

/-- Integer sources allow zero as well as nonzero occupied shift residues. -/
theorem integer_prime_compatibility_iff {m : ℕ} (h : Fin m → ℤ) (p : ℕ)
    (hp : p.Prime) (B : Finset (Fin m)) (hB : B.Nonempty) :
    (∃ a : ℕ, a < p ∧ correlationCompatible h (primeDivisorTuple p B) a) ↔
      B ∈ shiftSubsetFamily (fun i => h i % (p:ℤ)) := by
  classical
  have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpp : (0:ℤ) < p := by exact_mod_cast hp.pos
  have hmem : B ∈ shiftSubsetFamily (fun i => h i % (p:ℤ)) ↔
      ∃ i ∈ B, ∀ j ∈ B, h j % (p:ℤ) = h i % (p:ℤ) := by
    simp [shiftSubsetFamily]
  rw [hmem]
  constructor
  · rintro ⟨a,ha,hcompat⟩
    obtain ⟨i,hi⟩ := hB
    have hdiv (j : Fin m) (hj : j ∈ B) : (p:ℤ) ∣ (a:ℤ)+h j := by
      have ht := hcompat j
      simpa [primeDivisorTuple, hj] using ht
    refine ⟨i,hi,?_⟩
    intro j hj
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    have ht := dvd_sub (hdiv j hj) (hdiv i hi)
    convert ht using 1 <;> ring
  · rintro ⟨i,hi,hsame⟩
    let a : ℕ := ((-h i) % (p:ℤ)).toNat
    have ha0 : 0 ≤ (-h i) % (p:ℤ) := Int.emod_nonneg _ hp0
    have ha : (a:ℤ) = (-h i) % (p:ℤ) := Int.toNat_of_nonneg ha0
    have halt : a < p := by
      apply (Int.toNat_lt ha0).mpr
      exact Int.emod_lt_of_pos _ hpp
    have hroot : (a:ℤ) ≡ -h i [ZMOD (p:ℤ)] := by
      rw [ha]
      exact Int.mod_modEq _ _
    refine ⟨a,halt,?_⟩
    intro j
    by_cases hj : j ∈ B
    · have hji : h j ≡ h i [ZMOD (p:ℤ)] := hsame j hj
      have hr : (a:ℤ) ≡ -h j [ZMOD (p:ℤ)] :=
        hroot.trans ((Int.neg_modEq_neg.mpr hji).symm)
      have hd : (p:ℤ) ∣ (a:ℤ)+h j := by
        have ht := dvd_neg.mpr hr.dvd
        convert ht using 1 <;> ring
      simpa [primeDivisorTuple, hj] using hd
    · simp [primeDivisorTuple, hj]

/-- Each nonempty local coordinate selection contributes density 1/p when
its offsets occupy one residue, including residue zero. -/
theorem integer_tuple_density_prime {m : ℕ} (h : Fin m → ℤ) (p : ℕ)
    (hp : p.Prime) (B : Finset (Fin m)) (hB : B.Nonempty) :
    integerTupleDensity h (primeDivisorTuple p B) =
      if B ∈ shiftSubsetFamily (fun i => h i % (p:ℤ)) then (1:ℚ)/p else 0 := by
  classical
  unfold integerTupleDensity
  rw [correlationModulus_primeDivisorTuple p B hB]
  simp only [integer_prime_compatibility_iff h p hp B hB]

/-- The signed subset family at zero counts all occupied residues. -/
theorem integer_residue_subset_zero_sum (m : ℕ) (h : Fin m → ℤ) (p : ℕ) :
    (∑ B ∈ shiftSubsetFamily (fun i => h i % (p:ℤ)), (-1:ℂ)^B.card) =
      -((shiftValues (fun i => h i % (p:ℤ))).card:ℂ) := by
  have hh := shiftFamily_pole_exponent m (fun i => h i % (p:ℤ))
  rw [Finset.sum_neg_distrib] at hh
  have hz : (∑ B ∈ shiftSubsetFamily (fun i => h i % (p:ℤ)), (-1:ℤ)^B.card) =
      -((shiftValues (fun i => h i % (p:ℤ))).card:ℤ) := by linarith
  exact_mod_cast hz

/-- Integer-source Euler factor: denominator p, not p-1. -/
noncomputable def integerSourceFactor (m : ℕ) (h : Fin m → ℤ) (p : ℕ) (s : Fin m → ℂ) : ℂ :=
  1 + (∑ B ∈ shiftSubsetFamily (fun i => h i % (p:ℤ)),
    (-1:ℂ)^B.card * (p:ℂ)^(-(∑ i ∈ B, s i))) / (p:ℂ)

/-- At zero the integer local factor is 1−ν/p, with all residues counted. -/
theorem integer_source_factor_zero (m : ℕ) (h : Fin m → ℤ) (p : ℕ) :
    integerSourceFactor m h p (fun _ => 0) =
      1 - ((shiftValues (fun i => h i % (p:ℤ))).card:ℂ)/(p:ℂ) := by
  unfold integerSourceFactor
  simp only [Finset.sum_const_zero, neg_zero, Complex.cpow_zero, mul_one]
  rw [integer_residue_subset_zero_sum]
  ring

#print axioms integer_prime_compatibility_iff
#print axioms integer_tuple_density_prime
#print axioms integer_source_factor_zero
end GoldbachEvenClasses
