module
public import SmallRadiusMomentRounded
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The real scale log n tends to infinity through positive integer source
positions. -/
theorem natural_log_tendsto_atTop : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- The rounded real-parameter source becomes exactly n on log n. -/
theorem rounded_source_at_log_nat (n : ℕ) (hn : 0 < n) :
    ⌈Real.exp (Real.log n)⌉₊ = n := by
  rw [Real.exp_log (by exact_mod_cast hn), Nat.ceil_natCast]

/-- The rounded block length at log n is the natural floor of n^θ. -/
theorem rounded_block_at_log_nat (n : ℕ) (θ : ℝ) (hn : 0 < n) :
    ⌊Real.exp (θ * Real.log n)⌋₊ = ⌊(n:ℝ)^θ⌋₊ := by
  congr 1
  rw [Real.rpow_def_of_pos (by exact_mod_cast hn)]
  congr 1
  ring

/-- Restriction of any checked real-scale asymptotic to all natural source
positions, preserving its actual value rather than selecting a subsequence. -/
theorem tendsto_natural_sources_of_real_scale (f : ℝ → ℝ) (a : ℝ)
    (h : Tendsto f atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => f (Real.log n)) atTop (𝓝 a) :=
  h.comp natural_log_tendsto_atTop

#print axioms natural_log_tendsto_atTop
#print axioms rounded_source_at_log_nat
#print axioms rounded_block_at_log_nat
#print axioms tendsto_natural_sources_of_real_scale
end PrimeShifts
