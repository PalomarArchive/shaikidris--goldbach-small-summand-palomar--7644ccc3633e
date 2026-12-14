module
public import Goldbach.IntegerEulerLocal
public import CorrelationFinitePrimeChoices
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

theorem integerCompatibility_mul_coprime {m : ℕ} (h : Fin m → ℤ)
    (d e : Fin m → ℕ) (hd0 : 0 < correlationModulus d)
    (he0 : 0 < correlationModulus e)
    (hc : (correlationModulus d).Coprime (correlationModulus e)) :
    (∃ a : ℕ, a < correlationModulus (fun i => d i*e i) ∧
      correlationCompatible h (fun i => d i*e i) a) ↔
    (∃ a : ℕ, a < correlationModulus d ∧ correlationCompatible h d a) ∧
    (∃ b : ℕ, b < correlationModulus e ∧ correlationCompatible h e b) := by
  rw [correlationModulus_mul_coprime d e hc]
  constructor
  · rintro ⟨a, ha, hcompat⟩
    have hcs := (correlationCompatible_mul_coprime h d e a hc).mp hcompat
    exact ⟨⟨a % correlationModulus d, Nat.mod_lt a hd0,
      (correlationCompatible_modEq h d (Nat.mod_modEq a _)).mpr hcs.1⟩,
      ⟨a % correlationModulus e, Nat.mod_lt a he0,
      (correlationCompatible_modEq h e (Nat.mod_modEq a _)).mpr hcs.2⟩⟩
  · rintro ⟨⟨a, ha, had⟩, ⟨b, hb, hbe⟩⟩
    let c := Nat.chineseRemainder hc a b
    refine ⟨c, Nat.chineseRemainder_lt_mul hc a b (ne_of_gt hd0) (ne_of_gt he0), ?_⟩
    apply (correlationCompatible_mul_coprime h d e c hc).mpr
    exact ⟨(correlationCompatible_modEq h d c.property.1).mpr had,
      (correlationCompatible_modEq h e c.property.2).mpr hbe⟩

theorem integerTupleDensity_mul_coprime {m : ℕ} (h : Fin m → ℤ)
    (d e : Fin m → ℕ) (hd0 : 0 < correlationModulus d)
    (he0 : 0 < correlationModulus e)
    (hc : (correlationModulus d).Coprime (correlationModulus e)) :
    integerTupleDensity h (fun i => d i*e i) = integerTupleDensity h d * integerTupleDensity h e := by
  classical
  unfold integerTupleDensity
  rw [correlationModulus_mul_coprime d e hc]
  have heq := integerCompatibility_mul_coprime h d e hd0 he0 hc
  rw [correlationModulus_mul_coprime d e hc] at heq
  by_cases hd : ∃ a : ℕ, a < correlationModulus d ∧ correlationCompatible h d a
  · by_cases he : ∃ b : ℕ, b < correlationModulus e ∧ correlationCompatible h e b
    · have ht := heq.mpr ⟨hd, he⟩
      simp only [hd, he, ht, ↓reduceIte, Nat.cast_mul]
      ring
    · have ht : ¬ (∃ a : ℕ, a < correlationModulus d * correlationModulus e ∧
          correlationCompatible h (fun i => d i*e i) a) := fun hh => he (heq.mp hh).2
      simp [hd, he, ht]
  · have ht : ¬ (∃ a : ℕ, a < correlationModulus d * correlationModulus e ∧
        correlationCompatible h (fun i => d i*e i) a) := fun hh => hd (heq.mp hh).1
    simp [hd, ht]

#print axioms integerCompatibility_mul_coprime
#print axioms integerTupleDensity_mul_coprime
end GoldbachEvenClasses
