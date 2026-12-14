module
public import MomentActualWeight
public import MomentPrimeMarker
@[expose] public section
namespace PrimeShifts
open Finset

/-- The concrete truncated subset weight Z. -/
noncomputable def simplexFullWeight (N n M : ℕ) (w χ : ℝ → ℝ) (L : ℝ)
    (J : Finset ℤ) : ℝ :=
  ∑ S ∈ J.powerset,
    canonicalConcreteWeight N n (truncatedCumulativeSimplexTest M w χ L) S

/-- The paired reduced-list weight after deletion of shift a. -/
noncomputable def simplexDeletedWeight (N n M : ℕ) (w χ : ℝ → ℝ) (L : ℝ)
    (J : Finset ℤ) (a : ℤ) : ℝ :=
  ∑ S ∈ (J.erase a).powerset,
    concreteDivisorSum N n (S.orderEmbOfFin rfl)
      (fun d => truncatedCumulativeSimplexTest M w χ L S.card d +
        truncatedCumulativeSimplexTest M w χ L (S.card+1) (Fin.snoc d 1))

/-- The full concrete Z agrees with its paired reduced-list form on a large
prime target. -/
theorem simplexFullWeight_eq_deleted {N n p : ℕ} (a : ℤ) (J : Finset ℤ)
    (ha : a ∈ J) (hp : p.Prime) (hcut : N < p) (htarget : (n:ℤ)+a = (p:ℤ))
    (M : ℕ) (w χ : ℝ → ℝ) (L : ℝ) :
    simplexFullWeight N n M w χ L J = simplexDeletedWeight N n M w χ L J a := by
  exact truncated_simplex_weight_prime_deletion a J ha hp hcut htarget M w χ L

/-- The concrete one-shift prime marker majorizes the full concrete weight
on a prime target, as required before summing over the selected shifts. -/
theorem simplex_prime_marker_majorizes {N n p : ℕ} (a : ℤ) (J : Finset ℤ)
    (ha : a ∈ J) (hp : p.Prime) (hcut : N < p) (htarget : (n:ℤ)+a = (p:ℤ))
    (hN : 1 ≤ N) (M : ℕ) (w χ : ℝ → ℝ) (L : ℝ) (G : ℝ → ℝ) (hG : G 0 = 1) :
    (simplexFullWeight N n M w χ L J)^2 ≤
      (boundedPrimeMarker N p L G)^2 * (simplexDeletedWeight N n M w χ L J a)^2 := by
  exact prime_marker_square_dominance N p L G _ _ hp hcut hN hG
    (simplexFullWeight_eq_deleted a J ha hp hcut htarget M w χ L)

/-- The eventwise inequality summed over an arbitrary signed list. The
explicit target-range hypothesis corresponds to the manuscript's choice of
source interval, and avoids hiding negative or small-target cases. -/
theorem simplex_prime_marker_sum_majorizes {N n : ℕ} (J : Finset ℤ)
    (target : ℤ → ℕ) (hN : 1 ≤ N)
    (htarget : ∀ a ∈ J, (n:ℤ)+a = (target a:ℤ))
    (hcut : ∀ a ∈ J, N < target a)
    (M : ℕ) (w χ : ℝ → ℝ) (L : ℝ) (G : ℝ → ℝ) (hG : G 0 = 1) :
    (∑ a ∈ J, if (target a).Prime then (simplexFullWeight N n M w χ L J)^2 else 0) ≤
      ∑ a ∈ J, (boundedPrimeMarker N (target a) L G)^2 *
        (simplexDeletedWeight N n M w χ L J a)^2 := by
  classical
  apply Finset.sum_le_sum
  intro a ha
  by_cases hp : (target a).Prime
  · simp only [hp, ↓reduceIte]
    exact simplex_prime_marker_majorizes a J ha hp (hcut a ha) (htarget a ha) hN M w χ L G hG
  · simp only [hp, ↓reduceIte]
    positivity

#print axioms simplexFullWeight_eq_deleted
#print axioms simplex_prime_marker_majorizes
#print axioms simplex_prime_marker_sum_majorizes
end PrimeShifts
