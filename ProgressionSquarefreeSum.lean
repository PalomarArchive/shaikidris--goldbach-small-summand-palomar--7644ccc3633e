module
public import ProgressionPrimeProduct
public import DivisorCorrelation
@[expose] public section
namespace PrimeShifts
open Finset

/-- Squarefree weighted sums are bounded by the Euler product over primes
up to the modulus cutoff. -/
theorem squarefree_weight_sum_le_prime_product (K : ℕ) (Q : Finset ℕ)
    (a : ℝ) (ha : 0 ≤ a)
    (hQ : ∀ q ∈ Q, Squarefree q ∧ q ≤ K) :
    (∑ q ∈ Q, a^q.primeFactors.card/(q:ℝ)) ≤
      ∏ p ∈ (Finset.Icc 1 K).filter Nat.Prime, (1+a/(p:ℝ)) := by
  classical
  let P := (Finset.Icc 1 K).filter Nat.Prime
  let f : Finset ℕ → ℝ := fun S => ∏ p ∈ S, a/(p:ℝ)
  have hinj : Set.InjOn (fun q : ℕ => q.primeFactors) (↑Q : Set ℕ) := by
    intro q hq r hr heq
    have h1 := Nat.prod_primeFactors_of_squarefree (hQ q hq).1
    have h2 := Nat.prod_primeFactors_of_squarefree (hQ r hr).1
    change q.primeFactors = r.primeFactors at heq
    calc
      q = ∏ p ∈ q.primeFactors, p := h1.symm
      _ = ∏ p ∈ r.primeFactors, p := by rw [heq]
      _ = r := h2
  have hsub : Q.image (fun q => q.primeFactors) ⊆ P.powerset := by
    intro S hS
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hS
    apply Finset.mem_powerset.mpr
    intro p hp
    obtain ⟨hpprime,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    have hqpos : 0 < q := Nat.pos_of_ne_zero (hQ q hq).1.ne_zero
    have hpq : p ≤ q := Nat.le_of_dvd hqpos hpd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpprime.pos, hpq.trans (hQ q hq).2⟩,hpprime⟩
  have hvalue (q : ℕ) (hq : q ∈ Q) : f q.primeFactors = a^q.primeFactors.card/(q:ℝ) := by
    dsimp [f]
    rw [Finset.prod_div_distrib, Finset.prod_const]
    have hp := Nat.prod_primeFactors_of_squarefree (hQ q hq).1
    have hp' : (∏ p ∈ q.primeFactors, (p:ℝ)) = q := by
      rw [← Nat.cast_prod]
      exact_mod_cast hp
    rw [hp']
  calc
    _ = ∑ q ∈ Q, f q.primeFactors := by
      apply Finset.sum_congr rfl
      intro q hq
      exact (hvalue q hq).symm
    _ = ∑ S ∈ Q.image (fun q => q.primeFactors), f S := by
      symm
      exact Finset.sum_image (fun q hq r hr heq => hinj hq hr heq)
    _ ≤ ∑ S ∈ P.powerset, f S := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro S hS hn
      dsimp [f]
      apply Finset.prod_nonneg
      intro p hp
      positivity
    _ = _ := by
      dsimp [f,P]
      exact (Finset.prod_one_add _).symm

/-- The squarefree progression weights have a logarithmic-power reciprocal
sum, uniformly in the chosen set of moduli. -/
theorem squarefree_weight_sum_polylog (a : ℝ) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℕ) (Q : Finset ℕ), 2 ≤ K → 1 ≤ Real.log K →
      (∀ q ∈ Q, Squarefree q ∧ q ≤ K) →
      (∑ q ∈ Q, a^q.primeFactors.card/(q:ℝ)) ≤ C * (Real.log K)^(⌈a⌉₊) := by
  obtain ⟨C,hC,hbound⟩ := small_prime_weight_product_bound a ha
  refine ⟨C,hC,?_⟩
  intro K Q hK hlog hQ
  refine (squarefree_weight_sum_le_prime_product K Q a ha hQ).trans ?_
  apply hbound K ((Finset.Icc 1 K).filter Nat.Prime) hK hlog
  intro p hp
  exact ⟨(Finset.mem_filter.mp hp).2,(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩

/-- Cauchy–Schwarz bounds the weighted progression errors by the
unweighted error sum times a logarithmic power. -/
theorem weighted_progression_errors_polylog (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℕ) (Q : Finset ℕ) (E : ℕ → ℝ) (A : ℝ),
      2 ≤ K → 1 ≤ Real.log K → (∀ q ∈ Q, Squarefree q ∧ q ≤ K) →
      0 ≤ A → (∀ q ∈ Q, 0 ≤ E q) → (∀ q ∈ Q, E q ≤ A/q) →
      (∑ q ∈ Q, ((2:ℝ)^m)^q.primeFactors.card * E q)^2 ≤
        (∑ q ∈ Q, E q) * (A*C*(Real.log K)^(⌈((2:ℝ)^m)^2⌉₊)) := by
  let a : ℝ := ((2:ℝ)^m)^2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  obtain ⟨C,hC,hpoly⟩ := squarefree_weight_sum_polylog a ha
  refine ⟨C,hC,?_⟩
  intro K Q E A hK hlog hQ hA hE hbound
  have hc := weightedProgressionErrors_sq_le Q E (fun q => ((2:ℝ)^m)^q.primeFactors.card) A hA hE hbound
  have heq : (∑ q ∈ Q, (((2:ℝ)^m)^q.primeFactors.card)^2 * (A/q)) =
      A * (∑ q ∈ Q, a^q.primeFactors.card/(q:ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    dsimp [a]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    ring
  rw [heq] at hc
  have hsum : 0 ≤ ∑ q ∈ Q, E q := Finset.sum_nonneg hE
  have hp := hpoly K Q hK hlog hQ
  have hh := mul_le_mul_of_nonneg_left hp hA
  have hh' := mul_le_mul_of_nonneg_left hh hsum
  exact hc.trans (by simpa [a,mul_assoc] using hh')

#print axioms weighted_progression_errors_polylog

#print axioms squarefree_weight_sum_polylog

#print axioms squarefree_weight_sum_le_prime_product
end PrimeShifts
