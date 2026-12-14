module
public import MomentPrimeDeletion
@[expose] public section
namespace PrimeShifts
open Finset
open scoped ArithmeticFunction.Moebius

/-- One-coordinate divisor marker from the actual Möbius divisor sum. -/
noncomputable def boundedPrimeMarker (N p : ℕ) (L : ℝ) (G : ℝ → ℝ) : ℝ :=
    ∑ d ∈ (range (N+1)).filter (fun d => d ∣ p),
      (ArithmeticFunction.moebius d : ℝ) * G (Real.log d / L)

/-- For a prime target above the support cutoff, the actual divisor marker
is exactly one when G(0)=1. -/
theorem bounded_prime_marker_eq_one (N p : ℕ) (L : ℝ) (G : ℝ → ℝ)
    (hp : p.Prime) (hcut : N < p) (hN : 1 ≤ N) (hG : G 0 = 1) :
    boundedPrimeMarker N p L G = 1 := by
  unfold boundedPrimeMarker
  rw [prime_target_divisor_sum_collapses p N (range (N+1))
    (fun d => (ArithmeticFunction.moebius d : ℝ) * G (Real.log d / L))
    hp hcut (by simp; omega) (by intro d hd; have := mem_range.mp hd; omega)]
  simp [hG]

/-- Concrete event majorization after the target marker and the exact
subset-pairing equality have been established. -/
theorem prime_marker_square_dominance (N p : ℕ) (L : ℝ) (G : ℝ → ℝ)
    (Z Zdel : ℝ) (hp : p.Prime) (hcut : N < p) (hN : 1 ≤ N)
    (hG : G 0 = 1) (heq : Z = Zdel) :
    Z^2 ≤ (boundedPrimeMarker N p L G)^2 * Zdel^2 := by
  rw [bounded_prime_marker_eq_one N p L G hp hcut hN hG, heq]
  norm_num

#print axioms bounded_prime_marker_eq_one
#print axioms prime_marker_square_dominance
end PrimeShifts
