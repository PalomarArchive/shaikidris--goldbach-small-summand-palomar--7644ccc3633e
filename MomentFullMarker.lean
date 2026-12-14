module
public import MomentFullDivisorWeight
open scoped ArithmeticFunction.Moebius
@[expose] public section
namespace PrimeShifts
open Finset

/-- The full one-coordinate Möbius divisor marker for a nonzero target. -/
noncomputable def fullPrimeMarker (p : ℕ) (L : ℝ) (G : ℝ → ℝ) : ℝ :=
  ∑ d ∈ p.divisors, (ArithmeticFunction.moebius d : ℝ) * G (Real.log d / L)

/-- A marker whose test vanishes beyond the product cutoff agrees with its
bounded representation for every nonzero target. -/
theorem boundedPrimeMarker_eq_full (N p : ℕ) (L : ℝ) (G : ℝ → ℝ)
    (hp : p ≠ 0) (hSupport : ∀ d : ℕ, N < d → G (Real.log d / L) = 0) :
    boundedPrimeMarker N p L G = fullPrimeMarker p L G := by
  classical
  unfold boundedPrimeMarker fullPrimeMarker
  apply Finset.sum_subset
  · intro d hd
    have hm := Finset.mem_filter.mp hd
    exact Nat.mem_divisors.mpr ⟨hm.2,hp⟩
  · intro d hd hnot
    have hdiv := (Nat.mem_divisors.mp hd).1
    have hlarge : N < d := by
      apply lt_of_not_ge
      intro hle
      apply hnot
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hdiv⟩
    simp [hSupport d hlarge]

/-- The prime-event bound for the full manuscript-shaped divisor weight and
full marker, with explicit support and target-range hypotheses. -/
theorem full_simplex_prime_marker_sum_majorizes {N n : ℕ} (J : Finset ℤ)
    (target : ℤ → ℕ) (hN : 1 ≤ N)
    (htarget : ∀ a ∈ J, (n:ℤ)+a = (target a:ℤ))
    (hcut : ∀ a ∈ J, N < target a)
    (M : ℕ) (w χ : ℝ → ℝ) (L ρ : ℝ) (hL : 0 < L)
    (hNexp : Real.exp (ρ*L) ≤ N) (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (G : ℝ → ℝ) (hG : G 0 = 1)
    (hGsupport : ∀ d : ℕ, N < d → G (Real.log d / L) = 0) :
    (∑ a ∈ J, if (target a).Prime then (fullSimplexDivisorWeight n M w χ L J)^2 else 0) ≤
      ∑ a ∈ J, (fullPrimeMarker (target a) L G)^2 *
        (simplexDeletedWeight N n M w χ L J a)^2 := by
  classical
  have hnz : ∀ a ∈ J, (n:ℤ)+a ≠ 0 := by
    intro a ha
    rw [htarget a ha]
    have hp : target a ≠ 0 := by have := hcut a ha; omega
    exact_mod_cast hp
  have hweight := simplexFullWeight_eq_fullDivisorWeight (M := M) w χ L ρ J hL hNexp hχ hnz
  have hmajor := simplex_prime_marker_sum_majorizes J target hN htarget hcut M w χ L G hG
  rw [hweight] at hmajor
  convert hmajor using 1
  apply Finset.sum_congr rfl
  intro a ha
  have hp : target a ≠ 0 := by have := hcut a ha; omega
  rw [boundedPrimeMarker_eq_full N (target a) L G hp hGsupport]

#print axioms boundedPrimeMarker_eq_full
#print axioms full_simplex_prime_marker_sum_majorizes
end PrimeShifts
