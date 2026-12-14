module
public import MomentContraction
public import MomentTail
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

noncomputable def poissonCoefficient (α : ℝ) (j : ℕ) : ℝ := α^j / (j.factorial:ℝ)

/-- The limiting padded-binomial coefficients have the exact recurrence. -/
theorem poisson_coefficient_recurrence (α : ℝ) (j : ℕ) :
    ((j+1:ℕ):ℝ) * poissonCoefficient α (j+1) = α * poissonCoefficient α j := by
  have hf : (j.factorial:ℝ) ≠ 0 := by positivity
  have hj : ((j+1:ℕ):ℝ) ≠ 0 := by positivity
  simp only [poissonCoefficient,Nat.factorial_succ,Nat.cast_mul,pow_succ]
  field_simp

/-- The terminal Poisson-scaled coefficient has the same geometric tail
as the finite class coefficients when the scale budget holds. -/
theorem poisson_terminal_geometric_tail (M : ℕ) (α Λ : ℝ)
    (hα : 0 ≤ α) (hΛ : 0 < Λ) (hbudget : 4*α ≤ Λ) :
    poissonCoefficient α M * ((M:ℝ)/Λ)^M ≤
      (1/2:ℝ)^(M/2) * ∑ j ∈ range (M+1), poissonCoefficient α j * ((M:ℝ)/Λ)^j := by
  have ha (j : ℕ) : 0 ≤ poissonCoefficient α j := by
    dsimp [poissonCoefficient]
    exact div_nonneg (pow_nonneg hα _) (by positivity)
  apply moment_terminal_geometric_tail M (poissonCoefficient α) (fun j => ((M:ℝ)/Λ)^j)
    (fun j hj => ha j) (fun j hj => pow_nonneg (div_nonneg (by positivity) hΛ.le) _) ?_
  intro j hj hjM
  apply moment_recurrence_half_contraction M j (poissonCoefficient α) α Λ (ha j) hΛ hbudget hj
  exact le_of_eq (poisson_coefficient_recurrence α j)

#print axioms poisson_coefficient_recurrence
#print axioms poisson_terminal_geometric_tail
end GoldbachEvenClasses
