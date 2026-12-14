module
public import MomentSecondCombined
public import CorrelationSimplexSupport
@[expose] public section
namespace PrimeShifts
open Finset

/-- The cumulative simplex test evaluated directly at real coordinates. -/
noncomputable def cumulativeSimplexAt (M j : ℕ) (w χ : ℝ → ℝ)
    (t : Fin j → ℝ) : ℝ :=
  if j ≤ M then orthantCumulative (fun u : Fin j → ℝ =>
    (-1:ℝ)^j * χ (∑ i, u i) * ∏ i, w (u i)) t else 0

/-- The product of two tests has the sum of their simplex support budgets. -/
theorem cumulativeSimplex_pair_support (M j k : ℕ) (w χ : ℝ → ℝ)
    (ρ : ℝ) (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (z : Fin (j+k) → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hs : ρ+ρ < ∑ i, z i) :
    cumulativeSimplexAt M j w χ (fun i => z (Fin.castAdd k i)) *
      cumulativeSimplexAt M k w χ (fun i => z (Fin.natAdd j i)) = 0 := by
  classical
  rw [Fin.sum_univ_add] at hs
  by_cases hj : ρ ≤ ∑ i : Fin j, z (Fin.castAdd k i)
  · have hh := truncatedCumulativeSimplexTest_simplex_support M j w χ 1 ρ hχ
        (fun i => z (Fin.castAdd k i)) (fun i => hz _) hj
    change cumulativeSimplexAt M j w χ (fun i => z (Fin.castAdd k i)) = 0 at hh
    rw [hh, zero_mul]
  · have hk : ρ ≤ ∑ i : Fin k, z (Fin.natAdd j i) := by linarith
    have hh := truncatedCumulativeSimplexTest_simplex_support M k w χ 1 ρ hχ
        (fun i => z (Fin.natAdd j i)) (fun i => hz _) hk
    change cumulativeSimplexAt M k w χ (fun i => z (Fin.natAdd j i)) = 0 at hh
    rw [hh, mul_zero]

/-- The combined test vanishes for divisor products beyond exp(2 rho L). -/
theorem cumulativeSimplex_pair_product_cutoff (M j k Q : ℕ)
    (w χ : ℝ → ℝ) (L ρ : ℝ) (hL : 0 < L)
    (hQ : Real.exp ((ρ+ρ)*L) ≤ Q) (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (d : Fin (j+k) → ℕ) (hd : Q < ∏ i, d i) :
    truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd k i)) *
      truncatedCumulativeSimplexTest M w χ L k (fun i => d (Fin.natAdd j i)) = 0 := by
  classical
  let F : EuclideanSpace ℝ (Fin (j+k)) → ℂ := fun z =>
    ((cumulativeSimplexAt M j w χ (fun i => (WithLp.ofLp z) (Fin.castAdd k i)) *
      cumulativeSimplexAt M k w χ (fun i => (WithLp.ofLp z) (Fin.natAdd j i))) : ℝ)
  have hs : ∀ z : Fin (j+k) → ℝ, (∀ i, 0 ≤ z i) → ρ+ρ < ∑ i, z i →
      F (WithLp.toLp 2 z) = 0 := by
    intro z hz hs
    simp only [F, WithLp.ofLp_toLp, Complex.ofReal_eq_zero]
    exact cumulativeSimplex_pair_support M j k w χ ρ hχ z hz hs
  have ht := simplex_support_implies_product_cutoff F (ρ+ρ) L Q hL hQ hs d hd
  simpa [F, cumulativeSimplexAt, truncatedCumulativeSimplexTest] using ht

#print axioms cumulativeSimplex_pair_support
#print axioms cumulativeSimplex_pair_product_cutoff
end PrimeShifts
