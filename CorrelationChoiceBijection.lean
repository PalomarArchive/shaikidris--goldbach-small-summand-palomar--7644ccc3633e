module
public import CorrelationFiniteLimit
@[expose] public section

namespace PrimeShifts
open Finset

/-- A prime divides exactly those coordinates selected for that prime. -/
theorem dvd_primeChoiceTuple_iff {m : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (choice : ℕ → Finset (Fin m))
    (p : ℕ) (hpP : p ∈ P) (i : Fin m) :
    p ∣ primeChoiceTuple P choice i ↔ i ∈ choice p := by
  classical
  have hp := hP p hpP
  unfold primeChoiceTuple
  rw [hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, hd⟩
    by_cases hi : i ∈ choice q
    · have hd' : p ∣ q := by simpa [primeDivisorTuple, hi] using hd
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hP q hq)).mp hd'
      simpa [← heq] using hi
    · have : p ∣ 1 := by simpa [primeDivisorTuple, hi] using hd
      exact False.elim (hp.ne_one (Nat.dvd_one.mp this))
  · intro hi
    refine ⟨p, hpP, ?_⟩
    simp [primeDivisorTuple, hi]

/-- Different prime-coordinate choices give different divisor tuples. -/
theorem primeChoiceTuple_injective {m : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    Function.Injective (fun choice : ({p // p ∈ P} → Finset (Fin m)) =>
      primeChoiceTuple P (extendPrimeChoice P choice)) := by
  classical
  intro c d heq
  funext p
  ext i
  have hc := dvd_primeChoiceTuple_iff P hP (extendPrimeChoice P c) p.1 p.2 i
  have hd := dvd_primeChoiceTuple_iff P hP (extendPrimeChoice P d) p.1 p.2 i
  change primeChoiceTuple P (extendPrimeChoice P c) =
    primeChoiceTuple P (extendPrimeChoice P d) at heq
  have hpi := congrFun heq i
  rw [hpi] at hc
  have hh : i ∈ extendPrimeChoice P c p.1 ↔ i ∈ extendPrimeChoice P d p.1 := hc.symm.trans hd
  simpa [extendPrimeChoice, p.2] using hh

/-- Every squarefree tuple whose prime factors lie in P is reconstructed by
selecting each prime at the coordinates it divides. -/
theorem primeChoiceTuple_reconstruct {m : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (d : Fin m → ℕ)
    (hsq : ∀ i, Squarefree (d i))
    (hsupport : ∀ i, (d i).primeFactors ⊆ P) :
    primeChoiceTuple P (fun p => Finset.univ.filter (fun i => p ∣ d i)) = d := by
  classical
  funext i
  have heq : P.filter (fun p => p ∣ d i) = (d i).primeFactors := by
    ext p
    constructor
    · intro hp
      have hmem := Finset.mem_filter.mp hp
      apply Nat.mem_primeFactors.mpr
      refine ⟨hP p hmem.1, hmem.2, ?_⟩
      exact (hsq i).ne_zero
    · intro hp
      exact Finset.mem_filter.mpr ⟨hsupport i hp, (Nat.mem_primeFactors.mp hp).2.1⟩
  unfold primeChoiceTuple
  simp only [primeDivisorTuple, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← Finset.prod_filter, heq, Nat.prod_primeFactors_of_squarefree (hsq i)]

/-- Every tuple produced by finite prime choices has squarefree coordinates. -/
theorem primeChoiceTuple_squarefree {m : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (choice : ℕ → Finset (Fin m)) (i : Fin m) :
    Squarefree (primeChoiceTuple P choice i) := by
  classical
  have hprod : Squarefree (∏ p ∈ P, p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro a ha b hb hab
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hP a ha) (hP b hb)).mpr hab)
    · intro p hp
      exact (hP p hp).prime.squarefree
  have hd := (correlation_dvd_modulus (primeChoiceTuple P choice) i).trans
    (primeChoiceTuple_modulus_dvd P choice)
  exact hprod.squarefree_of_dvd hd

/-- The prime-choice encoding is a bijection onto squarefree tuples supported
on P; this is the reindexing needed for the finite divisor sum. -/
theorem primeChoiceTuple_exists_iff {m : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (d : Fin m → ℕ) :
    (∃ c : ({p // p ∈ P} → Finset (Fin m)),
      primeChoiceTuple P (extendPrimeChoice P c) = d) ↔
    (∀ i, Squarefree (d i) ∧ (d i).primeFactors ⊆ P) := by
  classical
  constructor
  · rintro ⟨c, rfl⟩ i
    constructor
    · exact primeChoiceTuple_squarefree P hP _ i
    · intro p hp
      have hpd := Nat.mem_primeFactors.mp hp
      have hdiv := hpd.2.1.trans ((correlation_dvd_modulus _ i).trans (primeChoiceTuple_modulus_dvd P _))
      obtain ⟨q, hq, hpq⟩ := (hpd.1.prime.dvd_finsetProd_iff _).mp hdiv
      have heq := (Nat.prime_dvd_prime_iff_eq hpd.1 (hP q hq)).mp hpq
      simpa [heq] using hq
  · intro hh
    let c : {p // p ∈ P} → Finset (Fin m) := fun p => Finset.univ.filter (fun i => p.1 ∣ d i)
    refine ⟨c, ?_⟩
    have heq : primeChoiceTuple P (extendPrimeChoice P c) =
        primeChoiceTuple P (fun p => Finset.univ.filter (fun i => p ∣ d i)) := by
      funext i
      unfold primeChoiceTuple
      apply Finset.prod_congr rfl
      intro p hp
      simp [extendPrimeChoice, c, hp]
    rw [heq]
    exact primeChoiceTuple_reconstruct P hP d (fun i => (hh i).1) (fun i => (hh i).2)

#print axioms primeChoiceTuple_exists_iff
#print axioms primeChoiceTuple_squarefree
#print axioms primeChoiceTuple_reconstruct
#print axioms primeChoiceTuple_injective
#print axioms dvd_primeChoiceTuple_iff
end PrimeShifts
