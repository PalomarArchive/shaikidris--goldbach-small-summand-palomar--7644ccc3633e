module
public import Goldbach.PoissonContraction
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- The limiting coefficients and the norm/cancellation estimates imply the
strict moment gap once the cancellation budget is below one quarter. -/
theorem poisson_moment_strict_gap (M : ℕ) (α Λ E δ : ℝ) (u v : ℕ → ℝ)
    (hα : 0 ≤ α) (hΛ : 0 < Λ) (hbudget : 4*α ≤ Λ)
    (hE : 0 ≤ E) (hδ : 0 ≤ δ)
    (hnorm : ∀ j ≤ M, ((M:ℝ)/Λ)^j / 2 ≤ u j)
    (hcancel : ∀ j < M, v j ≤ E * (δ * ((M:ℝ)/Λ)^j))
    (hterminal : v M ≤ E * ((M:ℝ)/Λ)^M)
    (hsmall : E * (α * (δ + (1/2:ℝ)^(M/2))) < 1/4) :
    (∑ j ∈ range (M+1), (j+1:ℝ) * poissonCoefficient α (j+1) * v j) <
      ∑ j ∈ range (M+1), poissonCoefficient α j * u j := by
  let a : ℕ → ℝ := poissonCoefficient α
  let x : ℕ → ℝ := fun j => ((M:ℝ)/Λ)^j
  let t : ℕ → ℝ := fun j => (if j < M then δ else 1) * x j
  let b : ℕ → ℝ := fun j => (j+1:ℝ) * a (j+1)
  have ha (j : ℕ) : 0 ≤ a j := by dsimp [a,poissonCoefficient]; positivity
  have hx (j : ℕ) : 0 ≤ x j := by dsimp [x]; positivity
  have ht (j : ℕ) : 0 ≤ t j := by dsimp [t]; split_ifs <;> positivity
  have hb (j : ℕ) : b j = α*a j := by
    dsimp [b,a]
    simpa only [Nat.cast_add, Nat.cast_one] using poisson_coefficient_recurrence α j
  have htail := poisson_terminal_geometric_tail M α Λ hα hΛ hbudget
  have hagg := moment_cancellation_aggregate M a b x u t α δ ((1/2:ℝ)^(M/2))
    (fun j hj => ha j) (fun j hj => hx j) (fun j hj => ht j) hα hδ
    (fun j hj => hnorm j hj) (fun j hj => le_of_eq (hb j))
    (fun j hj => by simp [t,hj]) (by simp [t]) htail
  let H : ℝ := ∑ j ∈ range (M+1), a j*x j
  have hH : 1 ≤ H := by
    have hh := Finset.single_le_sum (f := fun j : ℕ => a j*x j)
      (s := range (M+1)) (a := 0) ?_ (mem_range.mpr (by omega))
    · simpa [H,a,x,poissonCoefficient] using hh
    · intro j hj
      exact mul_nonneg (ha j) (hx j)
  have hupper : (∑ j ∈ range (M+1), b j * v j) ≤ E * ∑ j ∈ range (M+1), b j*t j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjM : j ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hbj : 0 ≤ b j := by rw [hb]; exact mul_nonneg hα (ha j)
    have hv : v j ≤ E*t j := by
      by_cases hjlt : j < M
      · simpa [t,hjlt,x,mul_assoc] using hcancel j hjlt
      · have heq : j = M := Nat.le_antisymm hjM (Nat.le_of_not_gt hjlt)
        subst j
        simpa [t,x] using hterminal
    have hh := mul_le_mul_of_nonneg_left hv hbj
    nlinarith
  have hbound : (∑ j ∈ range (M+1), b j * v j) ≤
      E * (α * (δ + (1/2:ℝ)^(M/2))) * H := by
    exact hupper.trans (by
      have hh := mul_le_mul_of_nonneg_left hagg.2 hE
      dsimp [H] at *
      nlinarith)
  have hlow := hagg.1
  change H/2 ≤ _ at hlow
  have hHpos : 0 < H := by linarith
  have hstrict : E * (α * (δ + (1/2:ℝ)^(M/2))) * H < H/4 := by
    nlinarith [mul_lt_mul_of_pos_right hsmall hHpos]
  change (∑ j ∈ range (M+1), b j * v j) < ∑ j ∈ range (M+1), a j * u j
  linarith

#print axioms poisson_moment_strict_gap
end GoldbachEvenClasses
