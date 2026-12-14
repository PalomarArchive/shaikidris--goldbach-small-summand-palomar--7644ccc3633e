module
public import ProgressionMangoldtTransfer
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- There are at most N squarefree moduli in the cutoff. -/
theorem squarefree_correlation_moduli_card_le (N : ℕ) :
    (squarefreeCorrelationModuli N).card ≤ N := by
  have hsub : squarefreeCorrelationModuli N ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have hh := Finset.card_le_card hsub
  simpa using hh

/-- Replacing the exact number of moduli by N gives the cost used in the
paper's prime-power removal argument. -/
theorem squarefree_prime_error_sum_le_mangoldt_cutoff (X Y : ℝ) (N : ℕ) (hXY : 1 ≤ X+Y) :
    (∑ q ∈ squarefreeCorrelationModuli N, maxReducedProgressionError (primesInBlock X Y) Y q) ≤
      (∑ q ∈ squarefreeCorrelationModuli N, maxMangoldtBlockError X Y q) +
        (N:ℝ) * (2*Real.sqrt (X+Y)*Real.log (X+Y)) := by
  have hc : ((squarefreeCorrelationModuli N).card:ℝ) ≤ N := by
    exact_mod_cast squarefree_correlation_moduli_card_le N
  have hp : 0 ≤ 2*Real.sqrt (X+Y)*Real.log (X+Y) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.log_nonneg hXY)
  have hh := squarefree_prime_error_sum_le_mangoldt X Y N hXY
  have hm := mul_le_mul_of_nonneg_right hc hp
  linarith

/-- Any fixed positive exponent margin absorbs every fixed logarithmic
power after the substitution X = exp L. -/
theorem prime_power_margin_absorbs_logs (δ : ℝ) (hδ : 0 < δ) (k : ℕ) :
    Tendsto (fun L : ℝ => L^(k+1) * Real.exp (-δ*L)) atTop (𝓝 0) := by
  simpa only [Real.rpow_natCast] using
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k+1:ℕ):ℝ) δ hδ

#print axioms prime_power_margin_absorbs_logs
#print axioms squarefree_correlation_moduli_card_le
#print axioms squarefree_prime_error_sum_le_mangoldt_cutoff
end PrimeShifts
