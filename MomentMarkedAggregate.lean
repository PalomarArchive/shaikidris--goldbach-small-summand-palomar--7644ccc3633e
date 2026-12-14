module
public import MomentMarkedBound
public import MomentClassContraction
public import MomentCancellation
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory Set Filter
open scoped ContDiff Topology

/-- The marked main sum is controlled by the cancellation error and the
geometric terminal tail for the actual reduced-class coefficients. -/
theorem marked_class_main_cancellation_bound (M : ℕ) (hM : 0 < M)
    (g χ G : ℝ → ℝ) (Λ B ρ : ℝ) (hΛ : 0 < Λ) (hB : 0 ≤ B)
    (hg : ∀ u, 0 ≤ g u) (hgs : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgzero : ∀ u, u < 0 → g u = 0)
    (hχ : ContDiff ℝ ∞ χ) (hχbound : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hmass : ∫ u, g u = Real.sqrt Λ) (hsquare : ∫ u, (g u)^2 = 1)
    (hlip : ∀ s t, |χ s - χ t| ≤ B * |s-t|)
    (J : Finset ℤ) (Q : ℕ) (L C : ℝ) (hL : 0 < L) (hC : 0 ≤ C)
    (hsize : (J.card : ℝ) *
      ((∏ p ∈ primeCutoff Q, (p:ℝ) / ((p:ℝ)-1)) / L) ≤ C)
    (hbudget : 4*C ≤ Λ) :
    let w := fun u : ℝ => (M:ℝ) / Real.sqrt Λ * g ((M:ℝ)*u)
    let energy := ∫ x : ℝ in Ioi 0, (deriv G x)^2
    let delta := ((B / ((M:ℝ)*Real.sqrt Λ)) * ∫ u, |u| * g u)^2
    let H := ∑ j ∈ range (M+1), momentClassCoefficient J Q j L * ((M:ℝ)/Λ)^j
    (∑ j ∈ range (M+1), (j+1 : ℝ) * markedSquareCoefficient M j w χ G *
      momentClassCoefficient J Q (j+1) L) ≤
      energy * (C * (delta + (1/2:ℝ)^(M/2)) * H) := by
  classical
  let a : ℕ → ℝ := fun j => momentClassCoefficient J Q j L
  let x : ℕ → ℝ := fun j => ((M:ℝ)/Λ)^j
  let delta : ℝ := ((B / ((M:ℝ)*Real.sqrt Λ)) * ∫ u, |u| * g u)^2
  let v : ℕ → ℝ := fun j => (if j < M then delta else 1) * x j
  let b : ℕ → ℝ := fun j => (j+1:ℝ) * a (j+1)
  have hMpos : (0:ℝ) < M := by exact_mod_cast hM
  have ha (j : ℕ) : 0 ≤ a j := (moment_class_coefficient_size_bound J Q j L C hL hsize).1
  have hx (j : ℕ) : 0 ≤ x j := pow_nonneg (div_nonneg hMpos.le hΛ.le) _
  have hd : 0 ≤ delta := sq_nonneg _
  have hb (j : ℕ) : b j ≤ C * a j := by
    have hh := moment_class_coefficient_recurrence J Q j L hL
    have hh' := mul_le_mul_of_nonneg_right hsize (ha j)
    simpa [a, b, Nat.cast_add, Nat.cast_one] using hh.trans hh'
  have htail := moment_class_terminal_tail J Q M L Λ C hL hΛ hsize hbudget
  have hagg := moment_cancellation_aggregate M a b x x v C delta ((1/2:ℝ)^(M/2))
    (fun j _ => ha j) (fun j _ => hx j)
    (fun j _ => mul_nonneg (by split_ifs <;> positivity) (hx j))
    hC hd (fun j _ => by have := hx j; linarith) (fun j _ => hb j)
    (fun j hj => by simp [v, hj]) (by simp [v]) htail
  have hsum := marked_class_main_sum_bound M g χ G (M:ℝ) Λ B ρ hMpos hΛ hB
    hg hgs hgc hgzero hχ hχbound hcut hmass hsquare hlip J Q L C hL hsize
  let energy : ℝ := ∫ x : ℝ in Ioi 0, (deriv G x)^2
  have henergy : 0 ≤ energy := integral_nonneg fun z => sq_nonneg _
  have heq : (∑ j ∈ range (M+1), (j+1:ℝ) *
      (energy * (if j < M then delta else 1) * x j) * a (j+1)) =
      energy * ∑ j ∈ range (M+1), b j * v j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [b,v]
    ring
  change _ ≤ energy * (C * (delta + (1/2:ℝ)^(M/2)) * ∑ j ∈ range (M+1), a j*x j)
  change _ ≤ ∑ j ∈ range (M+1), (j+1:ℝ) *
    (energy * (if j < M then delta else 1) * x j) * a (j+1) at hsum
  rw [heq] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_left hagg.2 henergy)

#print axioms marked_class_main_cancellation_bound
end PrimeShifts
