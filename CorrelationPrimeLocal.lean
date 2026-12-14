module
public import DivisorCorrelation
public import EulerGoodPrime
@[expose] public section

namespace PrimeShifts
open Finset

/-- A prime is included in precisely the coordinates indexed by B. -/
def primeDivisorTuple {m : ℕ} (p : ℕ) (B : Finset (Fin m)) (i : Fin m) : ℕ :=
  if i ∈ B then p else 1

/-- The LCM of a nonempty prime-coordinate tuple is the prime. -/
theorem correlationModulus_primeDivisorTuple {m : ℕ} (p : ℕ) (B : Finset (Fin m))
    (hB : B.Nonempty) : correlationModulus (primeDivisorTuple p B) = p := by
  classical
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro i _
    by_cases hi : i ∈ B <;> simp [primeDivisorTuple, hi]
  · obtain ⟨i, hi⟩ := hB
    have hh := correlation_dvd_modulus (primeDivisorTuple p B) i
    simpa [primeDivisorTuple, hi] using hh

/-- For a nonempty tuple, a reduced prime residue satisfies all divisibility
conditions exactly when the selected shifts share one nonzero residue. -/
theorem prime_reduced_compatibility_iff {m : ℕ} (h : Fin m → ℤ) (p : ℕ)
    (hp : p.Prime) (B : Finset (Fin m)) (hB : B.Nonempty) :
    (∃ a : ℕ, a < p ∧ a.Coprime p ∧
      correlationCompatible h (primeDivisorTuple p B) a) ↔
      B ∈ residueSubsetFamily h p := by
  classical
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpp : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hmem : B ∈ residueSubsetFamily h p ↔
      ∃ i ∈ B, h i % (p:ℤ) ≠ 0 ∧ ∀ j ∈ B, h j % (p:ℤ) = h i % (p:ℤ) := by
    simp [residueSubsetFamily]
  rw [hmem]
  constructor
  · rintro ⟨a, ha, hac, hcompat⟩
    obtain ⟨i, hi⟩ := hB
    have hdiv (j : Fin m) (hj : j ∈ B) : (p:ℤ) ∣ (a:ℤ) + h j := by
      have ht := hcompat j
      simpa [primeDivisorTuple, hj] using ht
    have hnota : ¬ p ∣ a := (hp.coprime_iff_not_dvd).mp hac.symm
    refine ⟨i, hi, ?_, ?_⟩
    · intro hzero
      have hdivh : (p:ℤ) ∣ h i := Int.dvd_iff_emod_eq_zero.mpr hzero
      have hdiva : (p:ℤ) ∣ (a:ℤ) := by
        have ht := dvd_sub (hdiv i hi) hdivh
        convert ht using 1; ring
      exact hnota (Int.natCast_dvd.mp hdiva)
    · intro j hj
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      apply Int.emod_eq_zero_of_dvd
      have ht := dvd_sub (hdiv j hj) (hdiv i hi)
      convert ht using 1; ring
  · rintro ⟨i, hi, hnonzero, hsame⟩
    let a : ℕ := ((-h i) % (p:ℤ)).toNat
    have ha0 : 0 ≤ (-h i) % (p:ℤ) := Int.emod_nonneg _ hp0
    have ha : (a:ℤ) = (-h i) % (p:ℤ) := Int.toNat_of_nonneg ha0
    have halt : a < p := by
      apply (Int.toNat_lt ha0).mpr
      exact Int.emod_lt_of_pos _ hpp
    have hroot : (a:ℤ) ≡ -h i [ZMOD (p:ℤ)] := by
      rw [ha]
      exact Int.mod_modEq _ _
    have hd_i : (p:ℤ) ∣ (a:ℤ) + h i := by
      have ht := dvd_neg.mpr hroot.dvd
      convert ht using 1; ring
    have hnota : ¬p ∣ a := by
      intro hpa
      have hia : (p:ℤ) ∣ (a:ℤ) := Int.natCast_dvd.mpr hpa
      have hih : (p:ℤ) ∣ h i := by
        have ht := dvd_sub hd_i hia
        convert ht using 1; ring
      exact hnonzero (Int.emod_eq_zero_of_dvd hih)
    have hac : a.Coprime p := ((hp.coprime_iff_not_dvd).mpr hnota).symm
    refine ⟨a, halt, hac, ?_⟩
    intro j
    by_cases hj : j ∈ B
    · have hji : h j ≡ h i [ZMOD (p:ℤ)] := hsame j hj
      have hr : (a:ℤ) ≡ -h j [ZMOD (p:ℤ)] :=
        hroot.trans ((Int.neg_modEq_neg.mpr hji).symm)
      have hd : (p:ℤ) ∣ (a:ℤ) + h j := by
        have ht := dvd_neg.mpr hr.dvd
        convert ht using 1; ring
      simpa [primeDivisorTuple, hj] using hd
    · simp [primeDivisorTuple, hj]

/-- Exact local value of the prime-source density for a nonempty selection. -/
theorem primeTupleDensity_primeDivisorTuple {m : ℕ} (h : Fin m → ℤ) (p : ℕ)
    (hp : p.Prime) (B : Finset (Fin m)) (hB : B.Nonempty) :
    primeTupleDensity h (primeDivisorTuple p B) =
      if B ∈ residueSubsetFamily h p then (1 : ℝ) / (p-1 : ℕ) else 0 := by
  classical
  unfold primeTupleDensity
  rw [correlationModulus_primeDivisorTuple p B hB]
  simp only [prime_reduced_compatibility_iff h p hp B hB, Nat.totient_prime hp]

/-- Selecting no coordinate leaves modulus one and density one. -/
theorem primeTupleDensity_empty {m : ℕ} (h : Fin m → ℤ) (p : ℕ) :
    primeTupleDensity h (primeDivisorTuple p ∅) = 1 := by
  classical
  have hmod : correlationModulus (primeDivisorTuple p (∅ : Finset (Fin m))) = 1 := by
    apply Nat.dvd_antisymm
    · apply Finset.lcm_dvd
      intro i _
      simp [primeDivisorTuple]
    · exact one_dvd _
  unfold primeTupleDensity
  rw [hmod]
  have hex : ∃ a : ℕ, a < 1 ∧ a.Coprime 1 ∧ correlationCompatible h (primeDivisorTuple p ∅) a := by
    refine ⟨0, by omega, by simp, ?_⟩
    change ∀ i, ((primeDivisorTuple p ∅ i : ℕ) : ℤ) ∣ (0:ℤ) + h i
    intro i
    simp [primeDivisorTuple]
  simp only [hex, ↓reduceIte]
  norm_num

#print axioms primeTupleDensity_empty
#print axioms primeTupleDensity_primeDivisorTuple
#print axioms prime_reduced_compatibility_iff
#print axioms correlationModulus_primeDivisorTuple
end PrimeShifts
