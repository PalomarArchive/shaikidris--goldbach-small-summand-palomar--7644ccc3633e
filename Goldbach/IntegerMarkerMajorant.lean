module
public import MomentMixedMajorant
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- On an arbitrary finite integer source set, the prime-hit weighted
square is bounded by the sum of marked deleted-square moments. -/
theorem integer_hit_moment_le_marked_moments {N M : ℕ} (P : Finset ℕ) (J : Finset ℤ)
    (target : ℕ → ℤ → ℕ) (w χ : ℝ → ℝ) (L ρ : ℝ) (G : ℝ → ℝ)
    (hN : 1 ≤ N) (hL : 0 < L)
    (hNexp : Real.exp (ρ*L) ≤ N) (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (hG : G 0 = 1) (hGsupport : ∀ d : ℕ, N < d → G (Real.log d / L) = 0)
    (htarget : ∀ n ∈ P, ∀ a ∈ J, (n:ℤ)+a = (target n a:ℤ))
    (hcut : ∀ n ∈ P, ∀ a ∈ J, N < target n a) :
    (∑ n ∈ P, (((J.filter (fun a => (target n a).Prime)).card:ℕ):ℝ) *
      (fullSimplexDivisorWeight n M w χ L J)^2) / (P.card:ℝ) ≤
    ∑ a ∈ J, (∑ n ∈ P,
      (fullPrimeMarker (target n a) L G)^2 * (simplexDeletedWeight N n M w χ L J a)^2) / (P.card:ℝ) := by
  classical
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ = ∑ n ∈ P, ∑ a ∈ J, if (target n a).Prime then (fullSimplexDivisorWeight n M w χ L J)^2 else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      exact (prime_hit_sum_eq_count J (target n) (fullSimplexDivisorWeight n M w χ L J)).symm
    _ ≤ ∑ n ∈ P, ∑ a ∈ J,
      (fullPrimeMarker (target n a) L G)^2 * (simplexDeletedWeight N n M w χ L J a)^2 := by
      apply Finset.sum_le_sum
      intro n hn
      exact full_simplex_prime_marker_sum_majorizes J (target n) hN (htarget n hn) (hcut n hn)
        M w χ L ρ hL hNexp hχ G hG hGsupport
    _ = _ := Finset.sum_comm

#print axioms integer_hit_moment_le_marked_moments
end GoldbachEvenClasses
