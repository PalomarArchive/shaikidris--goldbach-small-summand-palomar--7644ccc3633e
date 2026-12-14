module
public import EulerMertensCutoff
@[expose] public section
namespace PrimeShifts
open Finset

/-- Euler-product envelope used to control weighted squarefree modulus sums. -/
theorem small_prime_weight_product_bound (a : ℝ) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℕ) (P : Finset ℕ), 2 ≤ K → 1 ≤ Real.log K →
      (∀ p ∈ P, p.Prime ∧ p ≤ K) →
      (∏ p ∈ P, (1+a/(p:ℝ))) ≤ C * (Real.log K) ^ (⌈a⌉₊) := by
  classical
  obtain ⟨C₀,hC₀,hrecip⟩ := small_prime_reciprocal_bound
  refine ⟨Real.exp (a*C₀), (Real.exp_pos _).le, ?_⟩
  intro K P hK hk hp
  have hlogpos : 0 < Real.log K := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  have hsum := hrecip K P hK hp
  have hexpbound : (∏ p ∈ P, (1+a/(p:ℝ))) ≤
      Real.exp (a * (Real.log (Real.log K)+C₀)) := by
    calc
      _ ≤ ∏ p ∈ P, Real.exp (a/(p:ℝ)) := by
        apply Finset.prod_le_prod₀
        · intro p hpP
          positivity
        · intro p hpP
          simpa [add_comm] using Real.add_one_le_exp (a/(p:ℝ))
      _ = Real.exp (a * ∑ p ∈ P, 1/(p:ℝ)) := by
        rw [← Real.exp_sum, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro p hpP
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum ha)
  have hN : a ≤ (⌈a⌉₊:ℝ) := Nat.le_ceil a
  apply hexpbound.trans
  rw [show a*(Real.log (Real.log K)+C₀) = a*C₀ + a*Real.log (Real.log K) by ring,
    Real.exp_add, mul_comm a (Real.log (Real.log K)), ← Real.rpow_def_of_pos hlogpos]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hk hN

#print axioms small_prime_weight_product_bound
end PrimeShifts
