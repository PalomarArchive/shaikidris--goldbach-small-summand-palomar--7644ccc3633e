module
public import CorrelationPrimeLocal
public import Mathlib.RingTheory.Coprime.Lemmas
@[expose] public section

namespace PrimeShifts
open Finset

/-- The combined LCM is the product when the original LCMs are coprime. -/
theorem correlationModulus_mul_coprime {m : ℕ} (d e : Fin m → ℕ)
    (hc : (correlationModulus d).Coprime (correlationModulus e)) :
    correlationModulus (fun i => d i * e i) = correlationModulus d * correlationModulus e := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro i _
    exact Nat.mul_dvd_mul (correlation_dvd_modulus d i) (correlation_dvd_modulus e i)
  · apply hc.mul_dvd_of_dvd_of_dvd
    · apply Finset.lcm_dvd
      intro i _
      exact (dvd_mul_right (d i) (e i)).trans (correlation_dvd_modulus (fun i => d i*e i) i)
    · apply Finset.lcm_dvd
      intro i _
      exact (dvd_mul_left (e i) (d i)).trans (correlation_dvd_modulus (fun i => d i*e i) i)

/-- Divisibility compatibility separates across tuples with coprime moduli. -/
theorem correlationCompatible_mul_coprime {m : ℕ} (h : Fin m → ℤ)
    (d e : Fin m → ℕ) (n : ℕ)
    (hc : (correlationModulus d).Coprime (correlationModulus e)) :
    correlationCompatible h (fun i => d i*e i) n ↔
      correlationCompatible h d n ∧ correlationCompatible h e n := by
  constructor
  · intro ha
    constructor <;> intro i
    · have ht := ha i
      have hd : (d i:ℤ) ∣ ((d i*e i:ℕ):ℤ) := by exact_mod_cast dvd_mul_right (d i) (e i)
      exact hd.trans ht
    · have ht := ha i
      have hd : (e i:ℤ) ∣ ((d i*e i:ℕ):ℤ) := by exact_mod_cast dvd_mul_left (e i) (d i)
      exact hd.trans ht
  · rintro ⟨hd, he⟩ i
    have hci : (d i).Coprime (e i) := Nat.Coprime.of_dvd
      (correlation_dvd_modulus d i) (correlation_dvd_modulus e i) hc
    have ht := (hci.cast (R := ℤ)).mul_dvd (hd i) (he i)
    exact_mod_cast ht

/-- Compatibility depends only on the residue modulo the tuple LCM. -/
theorem correlationCompatible_modEq {m : ℕ} (h : Fin m → ℤ) (d : Fin m → ℕ)
    {a b : ℕ} (hab : a ≡ b [MOD correlationModulus d]) :
    correlationCompatible h d a ↔ correlationCompatible h d b := by
  unfold correlationCompatible
  apply forall_congr'
  intro i
  have hi : a ≡ b [MOD d i] := Nat.ModEq.of_dvd (correlation_dvd_modulus d i) hab
  have hiz : (a : ℤ) ≡ (b : ℤ) [ZMOD (d i : ℤ)] := Int.natCast_modEq_iff.mpr hi
  have hsum := hiz.add_right (h i)
  constructor
  · intro ha
    have ht := dvd_add ha hsum.dvd
    convert ht using 1; ring
  · intro hb
    have ht := dvd_sub hb hsum.dvd
    convert ht using 1; ring

/-- Reduced compatible residues exist for a product exactly when they exist
for both coprime component moduli. -/
theorem reducedCompatibility_mul_coprime {m : ℕ} (h : Fin m → ℤ)
    (d e : Fin m → ℕ) (hd0 : 0 < correlationModulus d)
    (he0 : 0 < correlationModulus e)
    (hc : (correlationModulus d).Coprime (correlationModulus e)) :
    (∃ a : ℕ, a < correlationModulus (fun i => d i*e i) ∧
      a.Coprime (correlationModulus (fun i => d i*e i)) ∧
      correlationCompatible h (fun i => d i*e i) a) ↔
    (∃ a : ℕ, a < correlationModulus d ∧ a.Coprime (correlationModulus d) ∧
      correlationCompatible h d a) ∧
    (∃ b : ℕ, b < correlationModulus e ∧ b.Coprime (correlationModulus e) ∧
      correlationCompatible h e b) := by
  rw [correlationModulus_mul_coprime d e hc]
  constructor
  · rintro ⟨a, ha, hac, hcompat⟩
    have hcs := (correlationCompatible_mul_coprime h d e a hc).mp hcompat
    have hcop := Nat.coprime_mul_iff_right.mp hac
    constructor
    · refine ⟨a % correlationModulus d, Nat.mod_lt a hd0, ?_, ?_⟩
      · change (a % correlationModulus d).gcd (correlationModulus d) = 1
        rw [(Nat.mod_modEq a (correlationModulus d)).gcd_eq]
        exact hcop.1
      · exact (correlationCompatible_modEq h d (Nat.mod_modEq a (correlationModulus d))).mpr hcs.1
    · refine ⟨a % correlationModulus e, Nat.mod_lt a he0, ?_, ?_⟩
      · change (a % correlationModulus e).gcd (correlationModulus e) = 1
        rw [(Nat.mod_modEq a (correlationModulus e)).gcd_eq]
        exact hcop.2
      · exact (correlationCompatible_modEq h e (Nat.mod_modEq a (correlationModulus e))).mpr hcs.2
  · rintro ⟨⟨a, ha, hac, had⟩, ⟨b, hb, hbc, hbe⟩⟩
    let c := Nat.chineseRemainder hc a b
    have hcq : (c:ℕ).Coprime (correlationModulus d) := by
      change (c:ℕ).gcd (correlationModulus d) = 1
      rw [c.property.1.gcd_eq]
      exact hac
    have hcr : (c:ℕ).Coprime (correlationModulus e) := by
      change (c:ℕ).gcd (correlationModulus e) = 1
      rw [c.property.2.gcd_eq]
      exact hbc
    refine ⟨c, Nat.chineseRemainder_lt_mul hc a b (ne_of_gt hd0) (ne_of_gt he0),
      Nat.Coprime.mul_right hcq hcr, ?_⟩
    apply (correlationCompatible_mul_coprime h d e c hc).mpr
    exact ⟨(correlationCompatible_modEq h d c.property.1).mpr had,
      (correlationCompatible_modEq h e c.property.2).mpr hbe⟩

/-- The prime-source tuple density is multiplicative over coprime tuple
moduli, including cases where either density is zero. -/
theorem primeTupleDensity_mul_coprime {m : ℕ} (h : Fin m → ℤ)
    (d e : Fin m → ℕ) (hd0 : 0 < correlationModulus d)
    (he0 : 0 < correlationModulus e)
    (hc : (correlationModulus d).Coprime (correlationModulus e)) :
    primeTupleDensity h (fun i => d i*e i) = primeTupleDensity h d * primeTupleDensity h e := by
  classical
  unfold primeTupleDensity
  rw [correlationModulus_mul_coprime d e hc]
  have heq := reducedCompatibility_mul_coprime h d e hd0 he0 hc
  rw [correlationModulus_mul_coprime d e hc] at heq
  by_cases hd : ∃ a : ℕ, a < correlationModulus d ∧ a.Coprime (correlationModulus d) ∧
      correlationCompatible h d a
  · by_cases he : ∃ b : ℕ, b < correlationModulus e ∧ b.Coprime (correlationModulus e) ∧
        correlationCompatible h e b
    · have ht := heq.mpr ⟨hd, he⟩
      simp only [hd, he, ht, ↓reduceIte, Nat.totient_mul hc, Nat.cast_mul]
      ring
    · have ht : ¬ (∃ a : ℕ, a < correlationModulus d * correlationModulus e ∧
          a.Coprime (correlationModulus d * correlationModulus e) ∧
          correlationCompatible h (fun i => d i*e i) a) := fun hh => he (heq.mp hh).2
      simp [hd, he, ht]
  · have ht : ¬ (∃ a : ℕ, a < correlationModulus d * correlationModulus e ∧
        a.Coprime (correlationModulus d * correlationModulus e) ∧
        correlationCompatible h (fun i => d i*e i) a) := fun hh => hd (heq.mp hh).1
    simp [hd, ht]

#print axioms primeTupleDensity_mul_coprime
#print axioms reducedCompatibility_mul_coprime
#print axioms correlationCompatible_modEq
#print axioms correlationCompatible_mul_coprime
#print axioms correlationModulus_mul_coprime
end PrimeShifts
