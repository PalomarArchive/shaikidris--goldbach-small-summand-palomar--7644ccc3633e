module
public import Mathlib
@[expose] public section
namespace PrimeShifts
open Finset ArithmeticFunction Chebyshev
open scoped ArithmeticFunction.vonMangoldt

/-- Von Mangoldt weight in one residue class on the source block. -/
noncomputable def mangoldtBlockResidue (X Y : ℝ) (q a : ℕ) : ℝ :=
  ∑ n ∈ (Ioc ⌊X⌋₊ ⌊X+Y⌋₊).filter (fun n => n % q = a), vonMangoldt n

/-- Maximal reduced-class discrepancy with von Mangoldt weights. -/
noncomputable def maxMangoldtBlockError (X Y : ℝ) (q : ℕ) : ℝ := by
  classical
  exact (insert 0 (range q)).sup' (by simp) fun a =>
    if a < q ∧ a.Coprime q then |mangoldtBlockResidue X Y q a - Y/q.totient| else 0
end PrimeShifts
