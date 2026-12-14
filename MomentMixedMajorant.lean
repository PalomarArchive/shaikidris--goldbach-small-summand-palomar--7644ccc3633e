module
public import MomentFullMarker
@[expose] public section
namespace PrimeShifts
open Finset

/-- Summing the event indicators equals the number of prime targets times
the squared weight. -/
theorem prime_hit_sum_eq_count (J : Finset ℤ) (target : ℤ → ℕ) (z : ℝ) :
    (∑ a ∈ J, if (target a).Prime then z^2 else 0) =
      (((J.filter (fun a => (target a).Prime)).card:ℕ):ℝ) * z^2 := by
  classical
  rw [← Finset.sum_filter]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- The actual prime-hit mixed second moment is bounded by the sum of the
marker-weighted deleted-list moments, after weighting and normalizing over
source primes. This is the finite inequality preceding (A.6). -/
theorem full_mixed_moment_le_marker_moments {N M : ℕ} (P : Finset ℕ) (J : Finset ℤ)
    (target : ℕ → ℤ → ℕ) (w χ : ℝ → ℝ) (L ρ Y : ℝ) (G : ℝ → ℝ)
    (hN : 1 ≤ N) (hL : 0 < L) (hY : 0 < Y)
    (hNexp : Real.exp (ρ*L) ≤ N) (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (hG : G 0 = 1) (hGsupport : ∀ d : ℕ, N < d → G (Real.log d / L) = 0)
    (hsource : ∀ n ∈ P, 1 ≤ n)
    (htarget : ∀ n ∈ P, ∀ a ∈ J, (n:ℤ)+a = (target n a:ℤ))
    (hcut : ∀ n ∈ P, ∀ a ∈ J, N < target n a) :
    (∑ n ∈ P, Real.log n *
      (∑ a ∈ J, if (target n a).Prime then (fullSimplexDivisorWeight n M w χ L J)^2 else 0)) / Y ≤
    (∑ a ∈ J, ∑ n ∈ P, Real.log n *
      ((fullPrimeMarker (target n a) L G)^2 * (simplexDeletedWeight N n M w χ L J a)^2)) / Y := by
  apply div_le_div_of_nonneg_right _ hY.le
  calc
    _ ≤ ∑ n ∈ P, Real.log n *
      (∑ a ∈ J, (fullPrimeMarker (target n a) L G)^2 * (simplexDeletedWeight N n M w χ L J a)^2) := by
        apply Finset.sum_le_sum
        intro n hn
        have hlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hsource n hn)
        exact mul_le_mul_of_nonneg_left
          (full_simplex_prime_marker_sum_majorizes J (target n) hN (htarget n hn) (hcut n hn)
            M w χ L ρ hL hNexp hχ G hG hGsupport) hlog
    _ = _ := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm

theorem full_hit_count_moment_le_marker_moments {N M : ℕ} (P : Finset ℕ) (J : Finset ℤ)
    (target : ℕ → ℤ → ℕ) (w χ : ℝ → ℝ) (L ρ Y : ℝ) (G : ℝ → ℝ)
    (hN : 1 ≤ N) (hL : 0 < L) (hY : 0 < Y)
    (hNexp : Real.exp (ρ*L) ≤ N) (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (hG : G 0 = 1) (hGsupport : ∀ d : ℕ, N < d → G (Real.log d / L) = 0)
    (hsource : ∀ n ∈ P, 1 ≤ n)
    (htarget : ∀ n ∈ P, ∀ a ∈ J, (n:ℤ)+a = (target n a:ℤ))
    (hcut : ∀ n ∈ P, ∀ a ∈ J, N < target n a) :
    (∑ n ∈ P, Real.log n *
      (((J.filter (fun a => (target n a).Prime)).card:ℕ):ℝ) * (fullSimplexDivisorWeight n M w χ L J)^2) / Y ≤
    (∑ a ∈ J, ∑ n ∈ P, Real.log n *
      ((fullPrimeMarker (target n a) L G)^2 * (simplexDeletedWeight N n M w χ L J a)^2)) / Y := by
  have h := full_mixed_moment_le_marker_moments (N := N) (M := M) P J target w χ L ρ Y G
    hN hL hY hNexp hχ hG hGsupport hsource htarget hcut
  simpa only [prime_hit_sum_eq_count, mul_assoc] using h

#print axioms full_hit_count_moment_le_marker_moments
#print axioms prime_hit_sum_eq_count
#print axioms full_mixed_moment_le_marker_moments
end PrimeShifts
