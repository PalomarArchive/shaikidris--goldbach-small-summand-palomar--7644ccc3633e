module
public import Goldbach.IntegerEulerSum
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

theorem integerTupleDensity_primeChoiceTuple {m : ℕ} (h : Fin m → ℤ)
    (P : Finset ℕ) (choice : ℕ → Finset (Fin m))
    (hP : ∀ p ∈ P, p.Prime) :
    integerTupleDensity h (primeChoiceTuple P choice) =
      ∏ p ∈ P, integerTupleDensity h (primeDivisorTuple p (choice p)) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
      have heq : primeChoiceTuple ∅ choice = primeDivisorTuple 2 ∅ := by
        funext i
        simp [primeChoiceTuple, primeDivisorTuple]
      simp [heq, integerTupleDensity_empty]
  | @insert p P hp ih =>
      have hpprime : p.Prime := hP p (Finset.mem_insert_self _ _)
      have hPprime (q : ℕ) (hq : q ∈ P) : q.Prime := hP q (Finset.mem_insert_of_mem hq)
      have hprodpos : 0 < ∏ q ∈ P, q := Finset.prod_pos (fun q hq => (hPprime q hq).pos)
      have hdpos : 0 < correlationModulus (primeChoiceTuple P choice) :=
        Nat.pos_of_dvd_of_pos (primeChoiceTuple_modulus_dvd P choice) hprodpos
      have hepos : 0 < correlationModulus (primeDivisorTuple p (choice p)) :=
        Nat.pos_of_dvd_of_pos (primeDivisorTuple_modulus_dvd p (choice p)) hpprime.pos
      have hprodcp : (∏ q ∈ P, q).Coprime p := by
        apply Nat.Coprime.prod_left
        intro q hq
        apply (Nat.coprime_primes (hPprime q hq) hpprime).mpr
        intro heq
        subst q
        exact hp hq
      have hc : (correlationModulus (primeChoiceTuple P choice)).Coprime
          (correlationModulus (primeDivisorTuple p (choice p))) :=
        Nat.Coprime.of_dvd (primeChoiceTuple_modulus_dvd P choice)
          (primeDivisorTuple_modulus_dvd p (choice p)) hprodcp
      have htuple : primeChoiceTuple (insert p P) choice =
          fun i => primeChoiceTuple P choice i * primeDivisorTuple p (choice p) i := by
        funext i
        simp [primeChoiceTuple, Finset.prod_insert hp, mul_comm]
      rw [htuple, integerTupleDensity_mul_coprime h _ _ hdpos hepos hc,
        ih (fun q hq => hPprime q hq), Finset.prod_insert hp]
      ring


theorem integerFiniteEulerProduct_eq_densityChoices {m : ℕ} (h : Fin m → ℤ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (s : Fin m → ℂ) :
    (∏ p : {p // p ∈ P}, integerSourceFactor m h p.1 s) =
      ∑ choice : ({p // p ∈ P} → Finset (Fin m)),
        ((∏ p : {p // p ∈ P},
            ((-1 : ℂ)^(choice p).card * ((p.1 : ℝ) : ℂ)^(-(∑ i ∈ choice p, s i)))) *
          (integerTupleDensity h (primeChoiceTuple P (extendPrimeChoice P choice)) : ℂ)) := by
  classical
  let weight := fun (p : {p // p ∈ P}) (B : Finset (Fin m)) =>
    (-1 : ℂ)^B.card * ((p.1 : ℝ) : ℂ)^(-(∑ i ∈ B, s i))
  let density := fun (p : {p // p ∈ P}) (B : Finset (Fin m)) =>
    (integerTupleDensity h (primeDivisorTuple p.1 B) : ℂ)
  have hlocal (p : {p // p ∈ P}) : integerSourceFactor m h p.1 s =
      ∑ B : Finset (Fin m), weight p B * density p B := by
    rw [← integerLocalDensitySum_eq_source h p.1 (hP p.1 p.2) s]
    simp [integerLocalDensitySum, weight, density]
  simp_rw [hlocal]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro choice _
  rw [Finset.prod_mul_distrib]
  congr 1
  have hd := integerTupleDensity_primeChoiceTuple h P (extendPrimeChoice P choice) hP
  rw [hd]
  push_cast
  rw [← Finset.prod_attach P]
  apply Finset.prod_congr rfl
  intro p hp
  simp [density, extendPrimeChoice, p.2]


#print axioms integerTupleDensity_primeChoiceTuple
#print axioms integerFiniteEulerProduct_eq_densityChoices
end GoldbachEvenClasses
