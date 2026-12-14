module
public import MomentConditionedRestriction
public import MomentMixedCombinedCutoff
@[expose] public section
namespace PrimeShifts
open Finset

/-- The mixed marker/deleted-list expansion on a good residue class uses
only divisor coordinates coprime to the conditioning modulus. -/
theorem conditioned_marker_deleted_square_coprime {N M : ℕ} (P : Finset ℕ)
    (J : Finset ℤ) (a : ℤ) (target : ℕ → ℕ) (w χ : ℝ → ℝ) (L : ℝ) (G : ℝ → ℝ)
    (W b : ℕ) (ha : a ∈ J)
    (hgood : ∀ h ∈ J, shiftGoodInClass W b h)
    (htarget : ∀ n ∈ P.filter (fun n => n % W = b), (n:ℤ)+a = (target n:ℤ))
    (hp : ∀ n ∈ P.filter (fun n => n % W = b), target n ≠ 0)
    (hGsupport : ∀ d : ℕ, N < d → G (Real.log d / L) = 0)
    (ρ : ℝ) (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N) (hχ : ∀ x, ρ ≤ |x| → χ x = 0) :
    (∑ n ∈ P.filter (fun n => n % W = b), Real.log n * ((fullPrimeMarker (target n) L G)^2 *
      (simplexDeletedWeight N n M w χ L J a)^2)) =
    ∑ S ∈ (J.erase a).powerset, ∑ T ∈ (J.erase a).powerset,
    divisorCorrelation (P.filter (fun n => n % W = b))
      ((boundedCorrelationTuples ((1+1)+(S.card+T.card)) (N^4)).filter
        (fun d => ∀ i, (d i).Coprime W))
      (Fin.append (Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => a))
        (Fin.append (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl)))
      (correlationPairTest
        (correlationPairTest (fun d => G (Real.log (d 0) / L)) (fun d => G (Real.log (d 0) / L)))
        (correlationPairTest
          (fun d => truncatedCumulativeSimplexTest M w χ L S.card d +
            truncatedCumulativeSimplexTest M w χ L (S.card+1) (Fin.snoc d 1))
          (fun d => truncatedCumulativeSimplexTest M w χ L T.card d +
            truncatedCumulativeSimplexTest M w χ L (T.card+1) (Fin.snoc d 1)))) := by
  classical
  rw [marker_deleted_square_combined_cutoff (P.filter (fun n => n % W = b)) J a target w χ L G
    htarget hp hGsupport ρ hL hN hχ]
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro T hT
  apply conditioned_correlation_restrict_coprime
  intro i
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hgood a ha
    | right i => simpa only [Fin.append_left, Fin.append_right] using hgood a ha
  | right i =>
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_right, Fin.append_left]
      apply hgood
      exact Finset.mem_of_mem_erase (Finset.mem_powerset.mp hS (S.orderEmbOfFin_mem rfl i))
    | right i =>
      simp only [Fin.append_right]
      apply hgood
      exact Finset.mem_of_mem_erase (Finset.mem_powerset.mp hT (T.orderEmbOfFin_mem rfl i))

#print axioms conditioned_marker_deleted_square_coprime
end PrimeShifts
