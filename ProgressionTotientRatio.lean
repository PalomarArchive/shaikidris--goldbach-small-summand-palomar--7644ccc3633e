module
public import ProgressionPrimeProduct
public import Mathlib.Data.Nat.Totient
@[expose] public section
namespace PrimeShifts
open Finset

/-- An elementary Euler-product upper bound on q/φ(q), uniform for q ≤ K. -/
theorem totient_ratio_le_prime_product (q : ℕ) (hq : 0 < q) :
    (q:ℝ)/(Nat.totient q:ℝ) ≤ ∏ p ∈ q.primeFactors, (1+2/(p:ℝ)) := by
  classical
  have hqR : (q:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hq)
  have hphi : 0 < Nat.totient q := Nat.totient_pos.mpr hq
  have hphiR : (Nat.totient q:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hphi)
  have heulerQ := Nat.totient_eq_mul_prod_factors q
  have heuler := congrArg (fun x : ℚ => (x:ℝ)) heulerQ
  push_cast at heuler
  have hprod : (∏ p ∈ q.primeFactors, (1 - (p:ℝ)⁻¹)) = (Nat.totient q:ℝ)/(q:ℝ) := by
    apply (eq_div_iff hqR).2
    simpa [mul_comm] using heuler.symm
  have hratio : (q:ℝ)/(Nat.totient q:ℝ) =
      ∏ p ∈ q.primeFactors, (1-(p:ℝ)⁻¹)⁻¹ := by
    rw [Finset.prod_inv_distrib, hprod, inv_div]
  rw [hratio]
  apply Finset.prod_le_prod₀
  · intro p hp
    apply inv_nonneg.mpr
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
    have hp0 : 0 < (p:ℝ) := by linarith
    have hinv : (p:ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hp0).2 (by linarith)
    linarith
  · intro p hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
    have hp0 : 0 < (p:ℝ) := by linarith
    have hpden : 0 < 1-(p:ℝ)⁻¹ := by
      have hinv : (p:ℝ)⁻¹ ≤ 1/2 := by
        simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hp2
      linarith
    rw [← one_div]
    apply (div_le_iff₀ hpden).2
    field_simp
    nlinarith [sq_nonneg ((p:ℝ)-2)]

/-- Uniform polylogarithmic totient-ratio envelope for all q ≤ K. -/
theorem totient_ratio_polylog :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K q : ℕ, 2 ≤ K → 1 ≤ Real.log K →
      0 < q → q ≤ K → (q:ℝ)/(Nat.totient q:ℝ) ≤ C * (Real.log K)^2 := by
  obtain ⟨C,hC,hbound⟩ := small_prime_weight_product_bound 2 (by norm_num)
  refine ⟨C,hC,?_⟩
  intro K q hK hlog hq hqK
  apply (totient_ratio_le_prime_product q hq).trans
  have hp (p : ℕ) (hp : p ∈ q.primeFactors) : p.Prime ∧ p ≤ K := by
    obtain ⟨hprime,hdvd,_⟩ := Nat.mem_primeFactors.mp hp
    exact ⟨hprime,(Nat.le_of_dvd hq hdvd).trans hqK⟩
  have hh := hbound K q.primeFactors hK hlog hp
  norm_num at hh
  exact hh

#print axioms totient_ratio_polylog

#print axioms totient_ratio_le_prime_product
end PrimeShifts
