module
public import SmallRadiusMomentSafe
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- One extra power of L absorbs the factor two in the endpoint envelope. -/
theorem logarithmic_saving_absorbs_doubled_scale (T : ℕ) (A Y L : ℝ)
    (hY : 0 ≤ Y) (hL : 1 ≤ L) (hpow : (2:ℝ)^T ≤ L)
    (hA : A ≤ Y / L^(T+1)) : A ≤ Y / (2*L)^T := by
  have hLp : 0 < L := by linarith
  have hden : (2*L)^T ≤ L^(T+1) := by
    rw [mul_pow, pow_succ]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hpow (show 0 ≤ L^T from pow_nonneg (by linarith) T)
  exact hA.trans (div_le_div_of_nonneg_left hY (by positivity) hden)

/-- An all-powers unweighted distribution estimate implies the saving at
scale 2L required by the conditioned moment theorem. -/
theorem unweighted_savings_at_doubled_scale
    (Y K : ℝ → ℕ) (P : ℝ → Finset ℕ)
    (hBV : ∀ T : ℕ, ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli (K L), maxReducedProgressionError (P L) (Y L) q) ≤
        (Y L:ℝ) / L^T) (T : ℕ) :
    ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli (K L), maxReducedProgressionError (P L) (Y L) q) ≤
        (Y L:ℝ) / (2*L)^T := by
  filter_upwards [hBV (T+1), eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop ((2:ℝ)^T)] with L hB hL hp
  exact logarithmic_saving_absorbs_doubled_scale T _ _ L (by positivity) hL hp hB

#print axioms logarithmic_saving_absorbs_doubled_scale
#print axioms unweighted_savings_at_doubled_scale
end PrimeShifts
