module
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Tactic
@[expose] public section
namespace PrimeShifts
open Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt

/-- A natural-endpoint von Mangoldt sum in a residue class. -/
noncomputable def endpointResidue (N q a : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, if n % q = a then vonMangoldt n else 0

/-- Its globally centred discrepancy, matching the ordinary weighted
Bombieri--Vinogradov convention. -/
noncomputable def endpointCentered (N q a : ℕ) : ℝ :=
  endpointResidue N q a - (∑ n ∈ Ioc 0 N, vonMangoldt n)/q.totient

/-- The target short-interval residue sum equals the difference of the
endpoint sums, with the same inclusion conventions. -/
theorem residue_interval_eq_endpoint_sub (A B q a : ℕ) (hAB : A ≤ B) :
    (∑ n ∈ (Ioc A B).filter (fun n => n % q = a), vonMangoldt n) =
      endpointResidue B q a - endpointResidue A q a := by
  have h := Finset.sum_Ioc_consecutive
    (fun n : ℕ => if n % q = a then vonMangoldt n else 0)
    (Nat.zero_le A) hAB
  rw [Finset.sum_filter]
  dsimp [endpointResidue]
  linarith

/-- Conversion to the target's interval centering separates the maximal
endpoint discrepancy from the global prime-number-theorem error. -/
theorem interval_centered_decomposition (A B q a : ℕ) (hAB : A ≤ B) (Y : ℝ) :
    (∑ n ∈ (Ioc A B).filter (fun n => n % q = a), vonMangoldt n) - Y/q.totient =
      endpointCentered B q a - endpointCentered A q a +
        ((∑ n ∈ Ioc A B, vonMangoldt n)-Y)/q.totient := by
  rw [residue_interval_eq_endpoint_sub A B q a hAB]
  have h := Finset.sum_Ioc_consecutive (fun n : ℕ => vonMangoldt n) (Nat.zero_le A) hAB
  dsimp [endpointCentered]
  rw [sub_div]
  have hd := congrArg (fun x : ℝ => x / (q.totient : ℝ)) h
  rw [add_div] at hd
  linarith

#print axioms residue_interval_eq_endpoint_sub
#print axioms interval_centered_decomposition
end PrimeShifts
