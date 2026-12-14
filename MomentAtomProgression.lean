module
public import MomentBlockAtom
public import ProgressionMaxError
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff Topology

/-- The modulus-one discrepancy is contained in the existing squarefree
sum of maximal reduced-class progression errors. -/
theorem modulus_one_error_le_squarefree_sum (P : Finset ℕ) (Y : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    |logPrimeResidue P 1 0 - Y| ≤
      ∑ q ∈ squarefreeCorrelationModuli N, maxReducedProgressionError P Y q := by
  classical
  have hmem : 1 ∈ squarefreeCorrelationModuli N := by
    simp [squarefreeCorrelationModuli, hN]
  have hpoint := reduced_progression_error_le_max P Y 1 0 (by omega) (by simp)
  have hsum := Finset.single_le_sum (f := fun q => maxReducedProgressionError P Y q)
    (fun q _ => maxReducedProgressionError_nonneg P Y q) hmem
  simpa using hpoint.trans hsum

/-- The unweighted progression saving already used for correlations also
supplies the prime-atom bound, without a separate mass hypothesis. -/
theorem prime_block_atom_bound_of_progression_sum (X Y z : ℝ) (N k : ℕ)
    (hX : 2 ≤ X) (hY : 0 < Y) (hYX : Y ≤ X) (hz : 1 ≤ z) (hN : 1 ≤ N)
    (hsave : (∑ q ∈ squarefreeCorrelationModuli N,
      maxReducedProgressionError (primesInBlock X Y) Y q) ≤ Y / z^k) :
    ∀ n ∈ primesInBlock X Y, Real.log n / Y ≤ 4 / (primesInBlock X Y).card := by
  have hpow : (1:ℝ) ≤ z^k := one_le_pow₀ hz
  have hdiv : Y / z^k ≤ Y := by
    exact div_le_self hY.le hpow
  have herr := (modulus_one_error_le_squarefree_sum (primesInBlock X Y) Y N hN).trans (hsave.trans hdiv)
  exact prime_block_atom_bound_of_modulus_one X Y Y hX hY hYX le_rfl herr

#print axioms modulus_one_error_le_squarefree_sum
#print axioms prime_block_atom_bound_of_progression_sum
end PrimeShifts
