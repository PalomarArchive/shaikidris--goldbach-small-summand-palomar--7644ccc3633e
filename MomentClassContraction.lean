module
public import MomentClassBound
public import MomentContraction
@[expose] public section
namespace PrimeShifts
open Finset

/-- The concrete reduced-class coefficients satisfy the binomial recurrence. -/
theorem moment_class_coefficient_recurrence (J : Finset ℤ) (Q j : ℕ) (L : ℝ)
    (hL : 0 < L) :
    ((j+1:ℕ):ℝ) * momentClassCoefficient J Q (j+1) L ≤
      ((J.card:ℝ) * ((∏ p ∈ primeCutoff Q, (p:ℝ) / ((p:ℝ)-1)) / L)) *
        momentClassCoefficient J Q j L := by
  let W := ∏ p ∈ primeCutoff Q, p
  let d : ℝ := ∏ p ∈ primeCutoff Q, (p:ℝ) / ((p:ℝ)-1)
  have hW : 0 < W := by
    dsimp [W]
    apply Finset.prod_pos
    intro p hp
    exact ((Finset.mem_filter.mp hp).2 : p.Prime).pos
  have hd : 0 ≤ d := by
    dsimp [d]
    apply Finset.prod_nonneg
    intro p hp
    have hp' : p.Prime := (Finset.mem_filter.mp hp).2
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp'.one_le
    exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hp1)
  exact (reduced_class_coefficients_bounds J W (d/L) hW (div_nonneg hd hL.le)).2.1 j

/-- The terminal contribution for the actual coefficients is bounded by the
geometric tail when the manuscript's scale budget holds. -/
theorem moment_class_terminal_tail (J : Finset ℤ) (Q M : ℕ) (L Λ C : ℝ)
    (hL : 0 < L) (hΛ : 0 < Λ)
    (hsize : (J.card : ℝ) *
      ((∏ p ∈ primeCutoff Q, (p:ℝ) / ((p:ℝ)-1)) / L) ≤ C)
    (hbudget : 4*C ≤ Λ) :
    momentClassCoefficient J Q M L * ((M:ℝ)/Λ)^M ≤
      (1/2:ℝ)^(M/2) * ∑ j ∈ range (M+1), momentClassCoefficient J Q j L * ((M:ℝ)/Λ)^j := by
  let a := fun j => momentClassCoefficient J Q j L
  let r : ℝ := (J.card : ℝ) * ((∏ p ∈ primeCutoff Q, (p:ℝ) / ((p:ℝ)-1)) / L)
  have ha (j : ℕ) : 0 ≤ a j := (moment_class_coefficient_size_bound J Q j L C hL hsize).1
  have hr : 4*r ≤ Λ := by dsimp [r]; linarith
  apply moment_terminal_geometric_tail M a (fun j => ((M:ℝ)/Λ)^j)
    (fun j _ => ha j) (fun j _ => pow_nonneg (div_nonneg (by positivity) hΛ.le) _) ?_
  intro j hj hjM
  exact moment_recurrence_half_contraction M j a r Λ (ha j) hΛ hr hj
    (moment_class_coefficient_recurrence J Q j L hL)

#print axioms moment_class_coefficient_recurrence
#print axioms moment_class_terminal_tail
end PrimeShifts
