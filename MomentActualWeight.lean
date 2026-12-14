module
public import MomentCumulativeSymmetry
@[expose] public section
namespace PrimeShifts
open Finset

theorem truncatedCumulativeSimplexTest_symmetric (M : ℕ) (w χ : ℝ → ℝ)
    (L : ℝ) (j : ℕ) (σ : Equiv.Perm (Fin j)) (d : Fin j → ℕ) :
    truncatedCumulativeSimplexTest M w χ L j (d ∘ σ) =
      truncatedCumulativeSimplexTest M w χ L j d := by
  classical
  unfold truncatedCumulativeSimplexTest
  split
  · exact orthantCumulative_divisor_symmetric
      (fun t : Fin j → ℝ => (-1:ℝ)^j * χ (∑ i, t i) * ∏ i, w (t i))
      (fun e t => simplex_test_symmetric j w χ e t) L σ d
  · rfl

/-- The exact prime-target deletion identity for the full subset sum using
these actual truncated cumulative simplex tests. -/
theorem truncated_simplex_weight_prime_deletion {N n p : ℕ} (a : ℤ) (J : Finset ℤ)
    (ha : a ∈ J) (hp : p.Prime) (hcut : N < p) (htarget : (n:ℤ)+a = (p:ℤ))
    (M : ℕ) (w χ : ℝ → ℝ) (L : ℝ) :
    let F := truncatedCumulativeSimplexTest M w χ L
    (∑ S ∈ J.powerset, canonicalConcreteWeight N n F S) =
      ∑ S ∈ (J.erase a).powerset,
        concreteDivisorSum N n (S.orderEmbOfFin rfl)
          (fun d => F S.card d + F (S.card+1) (Fin.snoc d 1)) := by
  classical
  exact canonical_full_weight_prime_deletion a J ha hp hcut htarget
    (truncatedCumulativeSimplexTest M w χ L)
    (fun j σ d => truncatedCumulativeSimplexTest_symmetric M w χ L j σ d)

#print axioms truncatedCumulativeSimplexTest_symmetric
#print axioms truncated_simplex_weight_prime_deletion
end PrimeShifts
