module
public import MomentFullMarker
@[expose] public section
namespace PrimeShifts
open Finset

/-- A one-coordinate marker supported below rho vanishes at every divisor
above the corresponding exponential cutoff. -/
theorem marker_support_from_simplex (N : ℕ) (L ρ : ℝ) (G : ℝ → ℝ)
    (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N)
    (hG : ∀ x, ρ ≤ x → G x = 0) :
    ∀ d : ℕ, N < d → G (Real.log d / L) = 0 := by
  intro d hd
  have hdR : (N:ℝ) < (d:ℝ) := by exact_mod_cast hd
  have hexp : Real.exp (ρ*L) < (d:ℝ) := hN.trans_lt hdR
  have hl := Real.log_lt_log (Real.exp_pos _) hexp
  rw [Real.log_exp] at hl
  apply hG
  exact le_of_lt ((lt_div_iff₀ hL).2 hl)

/-- The pointwise prime count times Z² is the sum of the individual
prime-event contributions. -/
theorem prime_target_count_mul_square (J : Finset ℤ) (target : ℤ → ℕ) (Z : ℝ) :
    ((J.filter (fun a => (target a).Prime)).card : ℝ) * Z^2 =
      ∑ a ∈ J, if (target a).Prime then Z^2 else 0 := by
  classical
  rw [← Finset.sum_filter]
  simp

/-- Weighted A.6 prime-event majorization, with the sum over source integers
and shifts exchanged. The source weights are arbitrary nonnegative values. -/
theorem weighted_full_simplex_prime_marker_bound {N M : ℕ}
    (P : Finset ℕ) (J : Finset ℤ) (target : ℕ → ℤ → ℕ) (weight : ℕ → ℝ)
    (hweight : ∀ n ∈ P, 0 ≤ weight n) (hN : 1 ≤ N)
    (htarget : ∀ n ∈ P, ∀ a ∈ J, (n:ℤ)+a = (target n a:ℤ))
    (hcut : ∀ n ∈ P, ∀ a ∈ J, N < target n a)
    (w χ : ℝ → ℝ) (L ρ : ℝ) (hL : 0 < L)
    (hNexp : Real.exp (ρ*L) ≤ N) (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (G : ℝ → ℝ) (hG0 : G 0 = 1) (hGcut : ∀ x, ρ ≤ x → G x = 0) :
    (∑ n ∈ P, weight n *
      (((J.filter (fun a => (target n a).Prime)).card : ℝ) *
        (fullSimplexDivisorWeight n M w χ L J)^2)) ≤
    ∑ a ∈ J, ∑ n ∈ P, weight n *
      ((fullPrimeMarker (target n a) L G)^2 *
        (simplexDeletedWeight N n M w χ L J a)^2) := by
  classical
  have hGsupport := marker_support_from_simplex N L ρ G hL hNexp hGcut
  calc
    (∑ n ∈ P, weight n *
      (((J.filter (fun a => (target n a).Prime)).card : ℝ) *
        (fullSimplexDivisorWeight n M w χ L J)^2)) ≤
      ∑ n ∈ P, weight n * ∑ a ∈ J,
        (fullPrimeMarker (target n a) L G)^2 *
          (simplexDeletedWeight N n M w χ L J a)^2 := by
      apply Finset.sum_le_sum
      intro n hn
      apply mul_le_mul_of_nonneg_left _ (hweight n hn)
      rw [prime_target_count_mul_square]
      exact full_simplex_prime_marker_sum_majorizes J (target n) hN (htarget n hn)
        (hcut n hn) M w χ L ρ hL hNexp hχ G hG0 hGsupport
    _ = ∑ a ∈ J, ∑ n ∈ P, weight n *
      ((fullPrimeMarker (target n a) L G)^2 *
        (simplexDeletedWeight N n M w χ L J a)^2) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]

/-- The source logarithmic weights in the manuscript are nonnegative for
positive source integers. -/
theorem log_source_weight_nonneg (n : ℕ) (hn : 1 ≤ n) : 0 ≤ Real.log n := by
  apply Real.log_nonneg
  exact_mod_cast hn

/-- The weighted prime-event bound with the manuscript's log-source weight. -/
theorem log_weighted_full_simplex_prime_marker_bound {N M : ℕ}
    (P : Finset ℕ) (J : Finset ℤ) (target : ℕ → ℤ → ℕ)
    (hP : ∀ n ∈ P, 1 ≤ n) (hN : 1 ≤ N)
    (htarget : ∀ n ∈ P, ∀ a ∈ J, (n:ℤ)+a = (target n a:ℤ))
    (hcut : ∀ n ∈ P, ∀ a ∈ J, N < target n a)
    (w χ : ℝ → ℝ) (L ρ : ℝ) (hL : 0 < L)
    (hNexp : Real.exp (ρ*L) ≤ N) (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (G : ℝ → ℝ) (hG0 : G 0 = 1) (hGcut : ∀ x, ρ ≤ x → G x = 0) :
    (∑ n ∈ P, Real.log n *
      (((J.filter (fun a => (target n a).Prime)).card : ℝ) *
        (fullSimplexDivisorWeight n M w χ L J)^2)) ≤
    ∑ a ∈ J, ∑ n ∈ P, Real.log n *
      ((fullPrimeMarker (target n a) L G)^2 *
        (simplexDeletedWeight N n M w χ L J a)^2) := by
  exact weighted_full_simplex_prime_marker_bound P J target (fun n => Real.log n)
    (fun n hn => log_source_weight_nonneg n (hP n hn)) hN htarget hcut w χ L ρ
    hL hNexp hχ G hG0 hGcut

#print axioms log_weighted_full_simplex_prime_marker_bound
#print axioms marker_support_from_simplex
#print axioms prime_target_count_mul_square
#print axioms weighted_full_simplex_prime_marker_bound
#print axioms log_source_weight_nonneg
end PrimeShifts
