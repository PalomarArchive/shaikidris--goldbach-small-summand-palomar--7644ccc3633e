module
public import MomentWeightedMarker
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory Set
open scoped ContDiff

/-- A smooth compactly supported prime marker, equal to one at zero,
vanishing above the prescribed positive budget, with finite derivative energy. -/
theorem exists_smooth_prime_marker (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
      G 0 = 1 ∧ (∀ x, ρ ≤ x → G x = 0) ∧
      Integrable (fun x => (deriv G x)^2) ∧
      0 ≤ ∫ x in Set.Ioi (0:ℝ), (deriv G x)^2 := by
  obtain ⟨G,hG,hGc,_,hone,hzero⟩ := exists_simplex_cutoff (ρ/2) ρ (by linarith) (by linarith)
  refine ⟨G,hG,hGc,?_,?_,?_,?_⟩
  · apply hone
    simp
    linarith
  · intro x hx
    apply hzero
    rw [abs_of_nonneg (by linarith : 0 ≤ x)]
    exact hx
  · have hd : Continuous (deriv G) := hG.continuous_deriv (by simp)
    have hc : HasCompactSupport (deriv G) := hGc.deriv
    have hsq : HasCompactSupport (fun x : ℝ => (deriv G x)^2) := by
      have hh : HasCompactSupport (fun x : ℝ => deriv G x * deriv G x) := hc.mul_right
      simpa only [pow_two] using hh
    exact (hd.pow 2).integrable_of_hasCompactSupport hsq
  · exact integral_nonneg (fun x => sq_nonneg _)

/-- At the manuscript cutoff the chosen marker satisfies the finite-divisor
support hypothesis used in the weighted prime-event inequality. -/
theorem exists_smooth_prime_marker_with_divisor_cutoff
    (N : ℕ) (L ρ : ℝ) (hL : 0 < L) (hρ : 0 < ρ)
    (hN : Real.exp (ρ*L) ≤ N) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
      G 0 = 1 ∧ (∀ x, ρ ≤ x → G x = 0) ∧
      (∀ d : ℕ, N < d → G (Real.log d / L) = 0) ∧
      Integrable (fun x => (deriv G x)^2) := by
  obtain ⟨G,hG,hGc,hG0,hcut,henergy,_⟩ := exists_smooth_prime_marker ρ hρ
  exact ⟨G,hG,hGc,hG0,hcut,marker_support_from_simplex N L ρ G hL hN hcut,henergy⟩

#print axioms exists_smooth_prime_marker
#print axioms exists_smooth_prime_marker_with_divisor_cutoff
end PrimeShifts
