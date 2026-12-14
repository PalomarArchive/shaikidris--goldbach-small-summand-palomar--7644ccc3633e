module
public import MomentAtomProgression
public import MangoldtBlockCore
public import Mathlib.NumberTheory.Chebyshev
@[expose] public section
namespace PrimeShifts
open Finset ArithmeticFunction Chebyshev
open scoped ArithmeticFunction.vonMangoldt

/-- The contribution of composite prime powers in any subset of [1,T]
is at most the global Chebyshev difference. -/
theorem von_mangoldt_nonprime_subset_bound (S : Finset ℕ) (T : ℝ) (hT : 1 ≤ T)
    (hS : S ⊆ Ioc 0 ⌊T⌋₊) :
    (∑ n ∈ S, vonMangoldt n) - (∑ n ∈ S.filter Nat.Prime, Real.log n) ≤
      2 * Real.sqrt T * Real.log T := by
  classical
  have heq : (∑ n ∈ S, vonMangoldt n) - (∑ n ∈ S.filter Nat.Prime, Real.log n) =
      ∑ n ∈ S.filter (fun n => ¬ n.Prime), vonMangoldt n := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hp : n.Prime
    · simp [hp, vonMangoldt_apply_prime hp]
    · simp [hp]
  rw [heq]
  calc
    _ ≤ ∑ n ∈ (Ioc 0 ⌊T⌋₊).filter (fun n => ¬ n.Prime), vonMangoldt n := by
      apply Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro n hn
        exact Finset.mem_filter.mpr ⟨hS (Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2⟩
      · intro n hn hnot
        exact vonMangoldt_nonneg
    _ = Chebyshev.psi T - Chebyshev.theta T := (Chebyshev.psi_sub_theta_eq_sum_not_prime T).symm
    _ ≤ 2 * Real.sqrt T * Real.log T := Chebyshev.psi_sub_theta_le hT

/-- Removing prime powers changes any residue-class weight by at most the
same global O(sqrt(X+Y) log(X+Y)) error, uniformly in the modulus. -/
theorem mangoldt_residue_prime_weight_difference (X Y : ℝ) (q a : ℕ)
    (hXY : 1 ≤ X+Y) :
    |mangoldtBlockResidue X Y q a - logPrimeResidue (primesInBlock X Y) q a| ≤
      2 * Real.sqrt (X+Y) * Real.log (X+Y) := by
  classical
  let S := (Ioc ⌊X⌋₊ ⌊X+Y⌋₊).filter (fun n => n % q = a)
  have hs : S ⊆ Ioc 0 ⌊X+Y⌋₊ := by
    intro n hn
    have hn' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_Ioc.mpr ⟨by omega, hn'.2⟩
  have hfilter : S.filter Nat.Prime = (primesInBlock X Y).filter (fun n => n % q = a) := by
    ext n
    simp [S, primesInBlock, and_left_comm, and_comm]
  have hbound := von_mangoldt_nonprime_subset_bound S (X+Y) hXY hs
  have hnonneg : 0 ≤ (∑ n ∈ S, vonMangoldt n) - (∑ n ∈ S.filter Nat.Prime, Real.log n) := by
    have hprime : (∑ n ∈ S.filter Nat.Prime, Real.log n) =
        ∑ n ∈ S, if n.Prime then Real.log n else 0 := by
      rw [Finset.sum_filter]
    rw [hprime, ← Finset.sum_sub_distrib]
    apply Finset.sum_nonneg
    intro n hn
    by_cases hp : n.Prime
    · simp [hp, vonMangoldt_apply_prime hp]
    · simp [hp, vonMangoldt_nonneg]
  change |(∑ n ∈ S, vonMangoldt n) - logPrimeResidue (primesInBlock X Y) q a| ≤ _
  change |(∑ n ∈ S, vonMangoldt n) -
    (∑ n ∈ (primesInBlock X Y).filter (fun n => n % q = a), Real.log n)| ≤ _
  rw [← hfilter, abs_of_nonneg hnonneg]
  exact hbound

#print axioms mangoldt_residue_prime_weight_difference
#print axioms von_mangoldt_nonprime_subset_bound
end PrimeShifts
