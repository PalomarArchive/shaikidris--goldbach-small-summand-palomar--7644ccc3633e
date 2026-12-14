module
public import MomentMarkedTerminal
public import MomentClassBound
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory Set Filter
open scoped ContDiff Topology

/-- Both cancellation and terminal estimates applied to the actual reduced
class coefficients in the prime-hit main term. -/
theorem marked_class_main_sum_bound (M : ℕ)
    (g χ G : ℝ → ℝ) (K Λ B ρ : ℝ) (hK : 0 < K) (hΛ : 0 < Λ) (hB : 0 ≤ B)
    (hg : ∀ u, 0 ≤ g u) (hgs : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgzero : ∀ u, u < 0 → g u = 0)
    (hχ : ContDiff ℝ ∞ χ) (hχbound : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hmass : ∫ u, g u = Real.sqrt Λ) (hsquare : ∫ u, (g u)^2 = 1)
    (hlip : ∀ s t, |χ s - χ t| ≤ B * |s-t|)
    (J : Finset ℤ) (Q : ℕ) (L C : ℝ) (hL : 0 < L)
    (hsize : (J.card : ℝ) *
      ((∏ p ∈ primeCutoff Q, (p:ℝ) / ((p:ℝ)-1)) / L) ≤ C) :
    let w := fun u : ℝ => K / Real.sqrt Λ * g (K*u)
    let energy := ∫ x : ℝ in Ioi 0, (deriv G x)^2
    let delta := ((B / (K*Real.sqrt Λ)) * ∫ u, |u| * g u)^2
    (∑ j ∈ range (M+1), (j+1 : ℝ) * markedSquareCoefficient M j w χ G *
        momentClassCoefficient J Q (j+1) L) ≤
      ∑ j ∈ range (M+1), (j+1 : ℝ) * (energy * (if j < M then delta else 1) * (K/Λ)^j) *
        momentClassCoefficient J Q (j+1) L := by
  classical
  let w : ℝ → ℝ := fun u => K / Real.sqrt Λ * g (K*u)
  let energy : ℝ := ∫ x : ℝ in Ioi 0, (deriv G x)^2
  let delta : ℝ := ((B / (K*Real.sqrt Λ)) * ∫ u, |u| * g u)^2
  change (∑ j ∈ range (M+1), (j+1 : ℝ) * markedSquareCoefficient M j w χ G *
    momentClassCoefficient J Q (j+1) L) ≤ _
  apply Finset.sum_le_sum
  intro j hj
  have hjM : j ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hc := (moment_class_coefficient_size_bound J Q (j+1) L C hL hsize).1
  have hcoeff : markedSquareCoefficient M j w χ G ≤
      energy * (if j < M then delta else 1) * (K/Λ)^j := by
    by_cases h : j < M
    · have hh := marked_square_coefficient_deletion_bound M j h g χ G K Λ B hK hΛ hB
        hg hgs hgc hgzero hχ hχbound hmass hsquare hlip
      simpa only [ite_eq_left h, ← mul_assoc] using hh
    · have heq : j = M := Nat.le_antisymm hjM (Nat.le_of_not_gt h)
      subst j
      have hh := marked_square_coefficient_terminal_bound M g χ G K Λ ρ hK hΛ hgs hgc hmass hsquare hχ hχbound hcut
      simpa using hh
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff (by positivity)) hc

#print axioms marked_class_main_sum_bound
end PrimeShifts
