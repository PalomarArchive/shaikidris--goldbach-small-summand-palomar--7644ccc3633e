module
public import SmallRadiusMomentBV
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- An additional logarithmic power absorbs an arbitrary fixed implicit
constant, with no sign assumption on the error being bounded. -/
theorem normalize_arbitrary_power_savings (E Y : ℝ → ℝ)
    (hY : ∀ᶠ L : ℝ in atTop, 0 ≤ Y L)
    (hO : ∀ T : ℕ, ∃ C : ℝ, ∀ᶠ L : ℝ in atTop,
      E L ≤ C * (Y L / L^T)) :
    ∀ T : ℕ, ∀ᶠ L : ℝ in atTop, E L ≤ Y L / L^T := by
  intro T
  obtain ⟨C,hC⟩ := hO (T+1)
  filter_upwards [hC,hY,eventually_ge_atTop (1:ℝ), eventually_ge_atTop C] with L he hYL hL hCL
  have hLp : 0 < L := by linarith
  have hq : 0 ≤ Y L / L^(T+1) := div_nonneg hYL (by positivity)
  have hc := mul_le_mul_of_nonneg_right hCL hq
  have heq : L * (Y L / L^(T+1)) = Y L / L^T := by
    rw [pow_succ]
    field_simp
  exact he.trans (by rw [← heq]; exact hc)

/-- The usual all-powers short-interval discrepancy statement, with an
exponent-dependent constant, supplies the normalized hypothesis. -/
theorem normalize_progression_savings (Y K : ℝ → ℕ) (P : ℝ → Finset ℕ)
    (hO : ∀ T : ℕ, ∃ C : ℝ, ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli (K L), maxReducedProgressionError (P L) (Y L) q) ≤
        C * ((Y L:ℝ) / L^T)) :
    ∀ T : ℕ, ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli (K L), maxReducedProgressionError (P L) (Y L) q) ≤
        (Y L:ℝ) / L^T := by
  apply normalize_arbitrary_power_savings _ (fun L => (Y L:ℝ)) _ hO
  exact Filter.Eventually.of_forall (fun L => by positivity)

#print axioms normalize_arbitrary_power_savings
#print axioms normalize_progression_savings
end PrimeShifts
