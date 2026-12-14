module
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory

/-- Cumulative orthant integral used to form the manuscript's F_j. -/
noncomputable def orthantCumulative {j : ℕ} (f : (Fin j → ℝ) → ℝ)
    (t : Fin j → ℝ) : ℝ :=
  ∫ u : Fin j → ℝ, if ∀ i, t i ≤ u i then f u else 0

/-- The manuscript's size-truncated cumulative simplex test evaluated at
logarithmic divisor coordinates. -/
noncomputable def truncatedCumulativeSimplexTest (M : ℕ) (w χ : ℝ → ℝ)
    (L : ℝ) (j : ℕ) (d : Fin j → ℕ) : ℝ :=
  if j ≤ M then
    orthantCumulative (fun t : Fin j → ℝ =>
      (-1:ℝ)^j * χ (∑ i, t i) * ∏ i, w (t i))
      (fun i => Real.log (d i) / L)
  else 0

end PrimeShifts
