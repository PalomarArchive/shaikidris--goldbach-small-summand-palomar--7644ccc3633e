module
public import Goldbach.IntegerPrimorialZero
public import Goldbach.IntegerSingularTail
public import EulerPrimorialTotient
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- With a small primorial, the zero-frequency quotient is its density ratio
to the number of distinct shifts, times 1+O(1/log K). The estimate is
uniform over shift patterns with log(2D) bounded by a constant times K. -/
theorem integer_primorial_zero_coefficient_estimate (m : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : Fin m → ℤ) (D : ℤ) (K : ℕ),
      (∀ i, h i ≠ 0) → 1 ≤ D → (∀ i, |h i| ≤ D) → 3 ≤ K →
      Real.log (2*(D:ℝ)) ≤ A*K →
      ∃ e : ℂ, ‖e‖ ≤ C / Real.log K ∧
        (∏' p : ℕ, integerPrimorialQuotientFactor m h (fun _ => 0) (primeCutoff K) p) =
          (primorialDensityRatio K)^(shiftValues h).card * (1+e) := by
  classical
  obtain ⟨C, hC, htail⟩ := integer_singular_tail_product_reciprocal_log m A hA
  refine ⟨C, hC, ?_⟩
  intro h D K hshift hD hDshift hK hscale
  let S := primeCutoff K
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime := by
    exact (Finset.mem_filter.mp hp).2
  have hS_iff (p : ℕ) : p ∈ S ↔ p.Prime ∧ p ≤ K := by
    simp [S, primeCutoff, and_comm]
  have hfactor : (∏ p ∈ S, ((1 - 1 / ((p : ℝ) : ℂ)) ^ (shiftValues h).card)⁻¹) =
      (primorialDensityRatio K)^(shiftValues h).card := by
    dsimp [primorialDensityRatio, S]
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p hp
    exact (inv_pow _ _).symm
  have htail_eq : (∏' p : ℕ, if p ∈ S then (1:ℂ) else integerSingularPrimeFactor m h p) =
      ∏' p : ℕ, integerSingularTailFactor m h K p := by
    congr 1
    funext p
    by_cases hp : p.Prime
    · by_cases hk : p ≤ K <;> simp [hS_iff, hp, hk, integerSingularTailFactor]
    · by_cases hk : p ≤ K <;> simp [hS_iff, hp, hk, integerSingularTailFactor, integerSingularPrimeFactor, integerPrimorialQuotientFactor]
  let e : ℂ := (∏' p : ℕ, integerSingularTailFactor m h K p) - 1
  refine ⟨e, htail h D K hshift hD hDshift hK hscale, ?_⟩
  simp only [Complex.ofReal_natCast] at hfactor
  rw [integerPrimorialQuotient_zero_tprod m h S hshift hS, hfactor, htail_eq]
  congr 1
  dsimp [e]
  ring


#print axioms integer_primorial_zero_coefficient_estimate
end GoldbachEvenClasses
