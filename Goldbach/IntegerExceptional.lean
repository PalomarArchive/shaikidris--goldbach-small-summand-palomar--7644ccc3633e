module
public import Goldbach.IntegerAbsoluteLocal
public import EulerExceptionalProducts
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- A uniform exponential bound for the integer-source quotient at every
prime, including primes with colliding or zero offset residues. -/
theorem integer_exceptional_local_bound (m : ℕ) (h : Fin m → ℤ) (p : ℕ)
    (s : Fin m → ℂ) (hp : p.Prime) (hs : ∀ i, 0 ≤ (s i).re) :
    ‖integerSourceFactor m h p s / paperComparisonFactor m h p s‖ ≤
      Real.exp (7 * (2:ℝ)^m / p) := by
  classical
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have habs : ‖integerSourceFactor m h p s‖ ≤ integerLocalAbsoluteSum h p s := by
    rw [← integerLocalDensitySum_eq_source h p hp s]
    unfold integerLocalDensitySum integerLocalAbsoluteSum
    exact norm_sum_le _ _
  have hb := integerLocalAbsoluteSum_bound h p hp s 0 (by norm_num) (by simpa using hs)
  simp only [neg_zero, Real.rpow_zero, one_div] at hb
  have hexp := Real.add_one_le_exp ((2:ℝ)^m / p)
  have hsour : ‖integerSourceFactor m h p s‖ ≤ Real.exp ((2:ℝ)^m / p) := by
    apply habs.trans
    apply hb.trans
    convert hexp using 1 <;> ring
  have hi := paper_primorial_local_bound m h p s hp2 hs
  change ‖(1:ℂ) / paperComparisonFactor m h p s‖ ≤ Real.exp (6*(2:ℝ)^m / p) at hi
  have hprod := mul_le_mul hsour hi (norm_nonneg _) (Real.exp_pos _).le
  calc
    _ = ‖integerSourceFactor m h p s‖ * ‖(1:ℂ) / paperComparisonFactor m h p s‖ := by
      simp only [div_eq_mul_inv, one_mul, norm_mul]
    _ ≤ Real.exp ((2:ℝ)^m / p) * Real.exp (6*(2:ℝ)^m / p) := hprod
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

#print axioms integer_exceptional_local_bound
end GoldbachEvenClasses
