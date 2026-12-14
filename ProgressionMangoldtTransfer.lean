module
public import ProgressionPrimePowers
public import MangoldtBlockCore
@[expose] public section
namespace PrimeShifts
open Finset ArithmeticFunction Chebyshev

/-- Prime-only discrepancy differs by at most the total non-prime-power
weight, uniformly in the modulus. -/
theorem max_prime_error_le_mangoldt_error (X Y : ℝ) (q : ℕ) (hXY : 1 ≤ X+Y) :
    maxReducedProgressionError (primesInBlock X Y) Y q ≤
      maxMangoldtBlockError X Y q + 2*Real.sqrt (X+Y)*Real.log (X+Y) := by
  classical
  have hmass : 0 ≤ 2*Real.sqrt (X+Y)*Real.log (X+Y) := by
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.log_nonneg hXY)
  have hmax : 0 ≤ maxMangoldtBlockError X Y q := by
    unfold maxMangoldtBlockError
    have hh := Finset.le_sup' (f := fun a : ℕ =>
      if a < q ∧ a.Coprime q then |mangoldtBlockResidue X Y q a - Y/q.totient| else 0)
      (Finset.mem_insert_self 0 (range q))
    split_ifs at hh
    · exact (abs_nonneg _).trans hh
    · exact hh
  unfold maxReducedProgressionError
  apply Finset.sup'_le
  intro a ha
  split_ifs with hp
  · have hm : |mangoldtBlockResidue X Y q a - Y/q.totient| ≤ maxMangoldtBlockError X Y q := by
      unfold maxMangoldtBlockError
      have ht := Finset.le_sup' (f := fun b : ℕ =>
        if b < q ∧ b.Coprime q then |mangoldtBlockResidue X Y q b - Y/q.totient| else 0) ha
      rw [ite_eq_left hp] at ht
      exact ht
    have hd := mangoldt_residue_prime_weight_difference X Y q a hXY
    calc
      _ ≤ |logPrimeResidue (primesInBlock X Y) q a - mangoldtBlockResidue X Y q a| +
          |mangoldtBlockResidue X Y q a - Y/q.totient| := abs_sub_le _ _ _
      _ ≤ maxMangoldtBlockError X Y q + 2*Real.sqrt (X+Y)*Real.log (X+Y) := by
        rw [abs_sub_comm] at hd
        linarith
  · linarith

/-- Summing over the exact squarefree set costs at most one global
prime-power bound for each modulus. -/
theorem squarefree_prime_error_sum_le_mangoldt (X Y : ℝ) (N : ℕ) (hXY : 1 ≤ X+Y) :
    (∑ q ∈ squarefreeCorrelationModuli N, maxReducedProgressionError (primesInBlock X Y) Y q) ≤
      (∑ q ∈ squarefreeCorrelationModuli N, maxMangoldtBlockError X Y q) +
        (squarefreeCorrelationModuli N).card * (2*Real.sqrt (X+Y)*Real.log (X+Y)) := by
  calc
    _ ≤ ∑ q ∈ squarefreeCorrelationModuli N,
        (maxMangoldtBlockError X Y q + 2*Real.sqrt (X+Y)*Real.log (X+Y)) := by
      exact Finset.sum_le_sum (fun q hq => max_prime_error_le_mangoldt_error X Y q hXY)
    _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]

#print axioms max_prime_error_le_mangoldt_error
#print axioms squarefree_prime_error_sum_le_mangoldt
end PrimeShifts
