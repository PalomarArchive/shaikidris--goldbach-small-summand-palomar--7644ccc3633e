module
public import MomentCumulativeSupport
public import Mathlib.NumberTheory.Divisors
@[expose] public section
namespace PrimeShifts
open Finset

/-- All positive divisor tuples for the signed target values. The target
values are assumed nonzero when this set represents the manuscript sum. -/
noncomputable def allShiftDivisorTuples {j : ℕ} (h : Fin j → ℤ) (n : ℕ) :
    Finset (Fin j → ℕ) :=
  Fintype.piFinset (fun i => ((n:ℤ) + h i).natAbs.divisors)

/-- A supported test gives the same concrete sum over bounded squarefree
tuples as the full finite product of divisor sets. -/
theorem concreteDivisorSum_eq_all_divisors {j N n : ℕ} (h : Fin j → ℤ)
    (A : (Fin j → ℕ) → ℝ)
    (hnz : ∀ i, (n:ℤ) + h i ≠ 0)
    (hSupport : ∀ d, N < ∏ i, d i → A d = 0) :
    concreteDivisorSum N n h A =
      ∑ d ∈ allShiftDivisorTuples h n, divisorCoefficient A d := by
  classical
  have hcompat (d : Fin j → ℕ) (hd : d ∈ allShiftDivisorTuples h n) :
      correlationCompatible h d n := by
    intro i
    have hi := (Fintype.mem_piFinset.mp hd) i
    exact Int.natCast_dvd.mpr (Nat.mem_divisors.mp hi).1
  unfold concreteDivisorSum
  apply Finset.sum_subset
  · intro d hd
    have hc := (Finset.mem_filter.mp hd).2
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Nat.mem_divisors.mpr
    exact ⟨Int.natCast_dvd.mp (hc i), Int.natAbs_ne_zero.mpr (hnz i)⟩
  · intro d hd hnot
    have hc := hcompat d hd
    by_cases hsf : ∀ i, Squarefree (d i)
    · have hlarge : N < ∏ i, d i := by
        apply lt_of_not_ge
        intro hprod
        apply hnot
        exact Finset.mem_filter.mpr ⟨(mem_bounded_correlation_iff d).mpr ⟨hsf,hprod⟩,hc⟩
      simp [divisorCoefficient, hSupport d hlarge]
    · obtain ⟨i,hi⟩ := not_forall.mp hsf
      unfold divisorCoefficient
      rw [Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hi]), zero_mul]

/-- The preceding equality for the actual cumulative simplex divisor tests. -/
theorem simplexDivisorSum_eq_all_divisors {j N n M : ℕ} (h : Fin j → ℤ)
    (w χ : ℝ → ℝ) (L ρ : ℝ) (hL : 0 < L)
    (hN : Real.exp (ρ*L) ≤ N) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hnz : ∀ i, (n:ℤ) + h i ≠ 0) :
    concreteDivisorSum N n h (truncatedCumulativeSimplexTest M w χ L j) =
      ∑ d ∈ allShiftDivisorTuples h n,
        divisorCoefficient (truncatedCumulativeSimplexTest M w χ L j) d := by
  apply concreteDivisorSum_eq_all_divisors h _ hnz
  intro d hd
  exact truncatedCumulativeSimplexTest_product_cutoff M j N w χ L ρ hL hN hcut d hd

#print axioms concreteDivisorSum_eq_all_divisors
#print axioms simplexDivisorSum_eq_all_divisors
end PrimeShifts
