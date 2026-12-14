module
public import CorrelationCoprime
public import CorrelationEulerLocal
@[expose] public section

namespace PrimeShifts
open Finset

/-- The divisor tuple induced by independently selecting coordinates at each
prime in a finite set. -/
noncomputable def primeChoiceTuple {m : ℕ} (P : Finset ℕ)
    (choice : ℕ → Finset (Fin m)) (i : Fin m) : ℕ :=
  ∏ p ∈ P, primeDivisorTuple p (choice p) i

/-- Its modulus divides the product of all selected primes. -/
theorem primeChoiceTuple_modulus_dvd {m : ℕ} (P : Finset ℕ)
    (choice : ℕ → Finset (Fin m)) :
    correlationModulus (primeChoiceTuple P choice) ∣ ∏ p ∈ P, p := by
  classical
  apply Finset.lcm_dvd
  intro i _
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  by_cases hi : i ∈ choice p <;> simp [primeDivisorTuple, hi]

/-- A single-prime selection has modulus dividing that prime, even when no
coordinate is selected. -/
theorem primeDivisorTuple_modulus_dvd {m : ℕ} (p : ℕ) (B : Finset (Fin m)) :
    correlationModulus (primeDivisorTuple p B) ∣ p := by
  classical
  apply Finset.lcm_dvd
  intro i _
  by_cases hi : i ∈ B <;> simp [primeDivisorTuple, hi]

/-- The actual tuple density factors over any finite set of distinct primes,
including local factors that vanish. -/
theorem primeTupleDensity_primeChoiceTuple {m : ℕ} (h : Fin m → ℤ)
    (P : Finset ℕ) (choice : ℕ → Finset (Fin m))
    (hP : ∀ p ∈ P, p.Prime) :
    primeTupleDensity h (primeChoiceTuple P choice) =
      ∏ p ∈ P, primeTupleDensity h (primeDivisorTuple p (choice p)) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
      have heq : primeChoiceTuple ∅ choice = primeDivisorTuple 2 ∅ := by
        funext i
        simp [primeChoiceTuple, primeDivisorTuple]
      simp [heq, primeTupleDensity_empty]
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
      rw [htuple, primeTupleDensity_mul_coprime h _ _ hdpos hepos hc,
        ih (fun q hq => hPprime q hq), Finset.prod_insert hp]
      ring

#print axioms primeTupleDensity_primeChoiceTuple
#print axioms primeChoiceTuple_modulus_dvd
end PrimeShifts

namespace PrimeShifts
open Finset

/-- Extend a choice on the finite prime set by the empty choice elsewhere. -/
noncomputable def extendPrimeChoice {m : ℕ} (P : Finset ℕ)
    (choice : {p // p ∈ P} → Finset (Fin m)) (p : ℕ) : Finset (Fin m) :=
  if hp : p ∈ P then choice ⟨p, hp⟩ else ∅

/-- Finite Euler product identity with actual CRT tuple densities. The sum is
over every assignment of coordinate subsets to the primes in P. -/
theorem finitePrimeEulerProduct_eq_densityChoices {m : ℕ} (h : Fin m → ℤ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (s : Fin m → ℂ) :
    (∏ p : {p // p ∈ P}, paperSourceFactor m h p.1 s) =
      ∑ choice : ({p // p ∈ P} → Finset (Fin m)),
        ((∏ p : {p // p ∈ P},
            ((-1 : ℂ)^(choice p).card * ((p.1 : ℝ) : ℂ)^(-(∑ i ∈ choice p, s i)))) *
          (primeTupleDensity h (primeChoiceTuple P (extendPrimeChoice P choice)) : ℂ)) := by
  classical
  let weight := fun (p : {p // p ∈ P}) (B : Finset (Fin m)) =>
    (-1 : ℂ)^B.card * ((p.1 : ℝ) : ℂ)^(-(∑ i ∈ B, s i))
  let density := fun (p : {p // p ∈ P}) (B : Finset (Fin m)) =>
    (primeTupleDensity h (primeDivisorTuple p.1 B) : ℂ)
  have hlocal (p : {p // p ∈ P}) : paperSourceFactor m h p.1 s =
      ∑ B : Finset (Fin m), weight p B * density p B := by
    rw [← primeLocalDensitySum_eq_source h p.1 (hP p.1 p.2) s]
    simp [primeLocalDensitySum, weight, density]
  simp_rw [hlocal]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro choice _
  rw [Finset.prod_mul_distrib]
  congr 1
  have hd := primeTupleDensity_primeChoiceTuple h P (extendPrimeChoice P choice) hP
  rw [hd]
  push_cast
  rw [← Finset.prod_attach P]
  apply Finset.prod_congr rfl
  intro p hp
  simp [density, extendPrimeChoice, p.2]

#print axioms finitePrimeEulerProduct_eq_densityChoices
end PrimeShifts
