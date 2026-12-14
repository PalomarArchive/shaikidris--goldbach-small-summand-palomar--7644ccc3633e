module
public import MomentCoefficients
@[expose] public section
namespace PrimeShifts
open Finset

/-- A positive-coefficient recurrence gives the factorial majorant in (A.2). -/
theorem moment_factorial_bound (a : ℕ → ℝ) (r : ℝ)
    (hr : 0 ≤ r) (hzero : a 0 ≤ 1)
    (hrec : ∀ j, ((j+1:ℕ):ℝ)*a (j+1) ≤ r*a j) :
    ∀ j, a j ≤ r^j / (Nat.factorial j : ℝ) := by
  intro j
  induction j with
  | zero => simpa using hzero
  | succ j ih =>
    have hj : (0:ℝ) < ((j+1:ℕ):ℝ) := by positivity
    have hf : (0:ℝ) < (Nat.factorial j : ℝ) := by positivity
    have hm := mul_le_mul_of_nonneg_left ih hr
    have hstep := (hrec j).trans hm
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    apply (le_div_iff₀ (mul_pos hj hf)).2
    have hstep' := mul_le_mul_of_nonneg_right hstep hf.le
    have heq : (r * (r^j / (Nat.factorial j : ℝ))) * (Nat.factorial j : ℝ) = r^(j+1) := by
      rw [pow_succ]
      field_simp
    rw [heq, pow_succ] at hstep'
    nlinarith

/-- The normalized binomial class averages have the exact bound (A.2). -/
theorem binomial_moment_factorial_bound {ι : Type*} (S : Finset ι)
    (weight : ι → ℝ) (count : ι → ℕ) (k : ℕ) (b : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ weight i) (hb : 0 ≤ b)
    (hk : ∀ i ∈ S, count i ≤ k) (hnorm : ∑ i ∈ S, weight i = 1) :
    ∀ j, 0 ≤ b^j * ∑ i ∈ S, weight i * (Nat.choose (count i) j : ℝ) ∧
      b^j * ∑ i ∈ S, weight i * (Nat.choose (count i) j : ℝ) ≤
        ((k:ℝ)*b)^j / (Nat.factorial j : ℝ) := by
  let a := fun j : ℕ => b^j * ∑ i ∈ S, weight i * (Nat.choose (count i) j : ℝ)
  have ha0 : a 0 ≤ 1 := by simp [a, hnorm]
  have hbound := moment_factorial_bound a ((k:ℝ)*b) (mul_nonneg (by positivity) hb) ha0
    (fun j => moment_coefficient_recurrence S weight count k j b hw hb hk)
  intro j
  constructor
  · apply mul_nonneg (pow_nonneg hb _) (Finset.sum_nonneg ?_)
    intro i hi
    exact mul_nonneg (hw i hi) (by positivity)
  · exact hbound j

#print axioms moment_factorial_bound
#print axioms binomial_moment_factorial_bound
end PrimeShifts
