module
public import CorrelationChoiceBijection
@[expose] public section

namespace PrimeShifts
open Finset
open scoped ArithmeticFunction.Moebius

/-- The prime factors of one chosen coordinate are precisely the primes
that selected it. -/
theorem primeChoiceTuple_primeFactors {m : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (choice : ℕ → Finset (Fin m)) (i : Fin m) :
    (primeChoiceTuple P choice i).primeFactors = P.filter (fun p => i ∈ choice p) := by
  classical
  have hval : primeChoiceTuple P choice i = ∏ p ∈ P.filter (fun p => i ∈ choice p), p := by
    unfold primeChoiceTuple
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p hp
    by_cases hi : i ∈ choice p <;> simp [primeDivisorTuple, hi]
  rw [hval]
  apply Nat.primeFactors_prod
  intro p hp
  exact hP p (Finset.mem_filter.mp hp).1

/-- A nonnegative integer product raised to a complex power factors over its
positive-real bases. -/
theorem nat_product_cpow (P : Finset ℕ) (f : ℕ → ℕ) (z : ℂ) :
    (((∏ p ∈ P, f p : ℕ) : ℂ)^z) = ∏ p ∈ P, ((f p : ℂ)^z) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
      rw [Finset.prod_insert hp, Finset.prod_insert hp]
      rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih]

/-- The signed Fourier weight of one chosen coordinate equals its Möbius
weight times its divisor raised to the required complex power. -/
theorem primeChoiceTuple_coordinate_weight {m : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (choice : ℕ → Finset (Fin m))
    (i : Fin m) (s : Fin m → ℂ) :
    (∏ p ∈ P.filter (fun p => i ∈ choice p),
      ((-1 : ℂ) * ((p:ℝ):ℂ)^(-s i))) =
      ((ArithmeticFunction.moebius (primeChoiceTuple P choice i) : ℤ) : ℂ) *
        ((primeChoiceTuple P choice i : ℂ)^(-s i)) := by
  classical
  let d := primeChoiceTuple P choice i
  have hd : Squarefree d := primeChoiceTuple_squarefree P hP choice i
  have hfac : d.primeFactors = P.filter (fun p => i ∈ choice p) :=
    primeChoiceTuple_primeFactors P hP choice i
  have hmu : ArithmeticFunction.moebius d = ∏ p ∈ d.primeFactors, (-1 : ℤ) := by
    rw [← ArithmeticFunction.isMultiplicative_moebius.prod_primeFactors hd]
    apply Finset.prod_congr rfl
    intro p hp
    exact ArithmeticFunction.moebius_apply_prime (Nat.mem_primeFactors.mp hp).1
  have hprod : d = ∏ p ∈ P.filter (fun p => i ∈ choice p), p := by
    rw [← hfac]
    exact (Nat.prod_primeFactors_of_squarefree hd).symm
  have hmuC : ((ArithmeticFunction.moebius d : ℤ) : ℂ) =
      ∏ p ∈ P.filter (fun p => i ∈ choice p), (-1 : ℂ) := by
    rw [hmu, hfac]
    push_cast
    rfl
  have hpow : ((d : ℂ)^(-s i)) =
      ∏ p ∈ P.filter (fun p => i ∈ choice p), ((p : ℂ)^(-s i)) := by
    rw [hprod, nat_product_cpow]
  change _ = ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((d : ℂ)^(-s i))
  rw [hmuC, hpow, ← Finset.prod_mul_distrib]
  simp only [Complex.ofReal_natCast]

/-- The product of the prime-choice Fourier weights is exactly the Möbius
and complex-power weight of the encoded divisor tuple. -/
theorem primeChoiceTuple_weight {m : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (choice : ℕ → Finset (Fin m)) (s : Fin m → ℂ) :
    (∏ p ∈ P, ((-1 : ℂ)^(choice p).card *
      ((p:ℝ):ℂ)^(-(∑ i ∈ choice p, s i)))) =
      ∏ i : Fin m,
        ((ArithmeticFunction.moebius (primeChoiceTuple P choice i) : ℤ) : ℂ) *
          ((primeChoiceTuple P choice i : ℂ)^(-s i)) := by
  classical
  calc
    _ = ∏ p ∈ P, ∏ i : Fin m,
        if i ∈ choice p then ((-1 : ℂ) * ((p:ℝ):ℂ)^(-s i)) else 1 := by
      apply Finset.prod_congr rfl
      intro p hp
      have hp0 : (0:ℝ) < p := by exact_mod_cast (hP p hp).pos
      rw [← Finset.prod_filter]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [Finset.prod_mul_distrib, Finset.prod_const, primePower_prod (choice p) s p hp0]
    _ = ∏ i : Fin m, ∏ p ∈ P,
        if i ∈ choice p then ((-1 : ℂ) * ((p:ℝ):ℂ)^(-s i)) else 1 := by
      rw [Finset.prod_comm]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [← Finset.prod_filter]
      exact primeChoiceTuple_coordinate_weight P hP choice i s

#print axioms primeChoiceTuple_weight
#print axioms primeChoiceTuple_coordinate_weight
#print axioms primeChoiceTuple_primeFactors
end PrimeShifts

namespace PrimeShifts
open Finset

/-- Squarefree tuples represented by choices at the primes in P. -/
noncomputable def primeSupportedTuples {m : ℕ} (P : Finset ℕ) : Finset (Fin m → ℕ) := by
  classical
  exact Finset.univ.image (fun c : ({p // p ∈ P} → Finset (Fin m)) =>
    primeChoiceTuple P (extendPrimeChoice P c))

/-- A finite Euler product equals the actual Möbius-weighted divisor-density
sum over all squarefree tuples supported on its primes. -/
theorem finitePrimeEulerProduct_eq_divisorTuples {m : ℕ} (h : Fin m → ℤ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (s : Fin m → ℂ) :
    (∏ p : {p // p ∈ P}, paperSourceFactor m h p.1 s) =
      ∑ d ∈ primeSupportedTuples (m := m) P,
        ((∏ i : Fin m, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ) *
          ((d i : ℂ)^(-s i))) * (primeTupleDensity h d : ℂ)) := by
  classical
  rw [finitePrimeEulerProduct_eq_densityChoices h P hP s]
  unfold primeSupportedTuples
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro choice _
    congr 1
    let ext := extendPrimeChoice P choice
    have hsort : (∏ p : {p // p ∈ P},
        ((-1 : ℂ)^(choice p).card * ((p.1:ℝ):ℂ)^(-(∑ i ∈ choice p, s i)))) =
        ∏ p ∈ P, ((-1 : ℂ)^(ext p).card * ((p:ℝ):ℂ)^(-(∑ i ∈ ext p, s i))) := by
      rw [← Finset.prod_coe_sort P (fun p : ℕ =>
        (-1 : ℂ)^(ext p).card * ((p:ℝ):ℂ)^(-(∑ i ∈ ext p, s i)))]
      apply Finset.prod_congr rfl
      intro p hp
      simp [ext, extendPrimeChoice, p.2]
    rw [hsort]
    exact primeChoiceTuple_weight P hP ext s
  · intro a ha b hb heq
    exact primeChoiceTuple_injective P hP heq

#print axioms finitePrimeEulerProduct_eq_divisorTuples
end PrimeShifts

namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- The genuine Möbius-weighted density sum over squarefree tuples with
prime factors below K. -/
noncomputable def finiteDivisorDensitySum {m : ℕ} (h : Fin m → ℤ)
    (s : Fin m → ℂ) (K : ℕ) : ℂ := by
  classical
  let P := (Finset.range K).filter Nat.Prime
  exact ∑ d ∈ primeSupportedTuples (m := m) P,
    ((∏ i : Fin m, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ) *
      ((d i : ℂ)^(-s i))) * (primeTupleDensity h d : ℂ))

/-- The increasing-prime-cutoff divisor-density sums converge to the actual
Euler product. Absolute summability over all tuples is a separate claim. -/
theorem finiteDivisorDensitySum_tendsto {m : ℕ} (h : Fin m → ℤ)
    (s : Fin m → ℂ) (hshift : ∀ i, h i ≠ 0) (hs : ∀ i, 0 < (s i).re) :
    Tendsto (finiteDivisorDensitySum h s) atTop
      (𝓝 (∏' p : ℕ, paperDensityFactor m h s p)) := by
  classical
  have ht := finiteDensityChoiceSum_tendsto h s hshift hs
  apply ht.congr'
  filter_upwards with K
  let P := (Finset.range K).filter Nat.Prime
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := (Finset.mem_filter.mp hp).2
  have hchoices := finitePrimeEulerProduct_eq_densityChoices h P hP s
  have hdivisors := finitePrimeEulerProduct_eq_divisorTuples h P hP s
  have hchoices' : (∏ p : {p // p ∈ P}, paperSourceFactor m h p.1 s) =
      finiteDensityChoiceSum h s K := hchoices
  have hdivisors' : (∏ p : {p // p ∈ P}, paperSourceFactor m h p.1 s) =
      finiteDivisorDensitySum h s K := hdivisors
  exact hchoices'.symm.trans hdivisors'

#print axioms finiteDivisorDensitySum_tendsto
end PrimeShifts

namespace PrimeShifts

/-- The finite summation domain is exactly the squarefree divisor tuples
whose prime factors lie in the selected prime set. -/
theorem mem_primeSupportedTuples_iff {m : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (d : Fin m → ℕ) :
    d ∈ primeSupportedTuples (m := m) P ↔
      ∀ i, Squarefree (d i) ∧ (d i).primeFactors ⊆ P := by
  classical
  rw [← primeChoiceTuple_exists_iff P hP d]
  simp [primeSupportedTuples]

#print axioms mem_primeSupportedTuples_iff
end PrimeShifts
