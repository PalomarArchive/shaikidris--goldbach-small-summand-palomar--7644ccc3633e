module
public import Goldbach.PoissonGap
public import MomentMarkedTerminal
public import MomentOrthantLower
@[expose] public section
namespace GoldbachEvenClasses
open Finset MeasureTheory Set PrimeShifts
open scoped ContDiff Topology

/-- The manuscript's scaled smooth product tests have a strict limiting
moment gap whenever their explicit cancellation budget is below one quarter. -/
theorem constructed_test_limiting_gap (M : ℕ) (α Λ β ρ B : ℝ)
    (g χ G : ℝ → ℝ) (hM : 0 < M) (hα : 0 ≤ α) (hΛ : 0 < Λ)
    (hbudget : 4*α ≤ Λ) (hβ : 0 < β) (hB : 0 ≤ B)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hgn : ∀ u, 0 ≤ g u)
    (hgv : ∃ r : ℝ, 0 < r ∧ ∀ u, u < r → g u = 0)
    (hmass : ∫ u, g u = Real.sqrt Λ) (hsquare : ∫ u, (g u)^2 = 1)
    (hgmoment : (∫ u, u*(g u)^2) < β/2)
    (hχ : ContDiff ℝ ∞ χ) (hc : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hone : ∀ x, |x| ≤ β → χ x = 1) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hlip : ∀ s t, |χ s - χ t| ≤ B*|s-t|)
    (hsmall : (∫ x : ℝ in Ioi 0, (deriv G x)^2) *
      (α * (((B / ((M:ℝ)*Real.sqrt Λ)) * ∫ u, |u| * g u)^2 + (1/2:ℝ)^(M/2))) < 1/4) :
    let w := fun u : ℝ => (M:ℝ) / Real.sqrt Λ * g ((M:ℝ)*u)
    (∑ j ∈ range (M+1), (j+1:ℝ) * (α^(j+1)/((j+1).factorial:ℝ)) *
      markedSquareCoefficient M j w χ G) <
    ∑ j ∈ range (M+1), (α^j/(j.factorial:ℝ)) *
      (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Ioi (0:ℝ)),
        (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ) := by
  classical
  let w : ℝ → ℝ := fun u => (M:ℝ) / Real.sqrt Λ * g ((M:ℝ)*u)
  let E : ℝ := ∫ x : ℝ in Ioi 0, (deriv G x)^2
  let δ : ℝ := ((B / ((M:ℝ)*Real.sqrt Λ)) * ∫ u, |u| * g u)^2
  let u : ℕ → ℝ := fun j => ∫ t : Fin j → ℝ in Set.univ.pi (fun _ => Ioi (0:ℝ)),
    (lightTruncatedSimplexIntegrand M j w χ t)^2
  let v : ℕ → ℝ := fun j => markedSquareCoefficient M j w χ G
  have hMP : (0:ℝ) < M := by exact_mod_cast hM
  have hgzero : ∀ x, x < 0 → g x = 0 := by
    obtain ⟨r,hr,hgr⟩ := hgv
    intro x hx
    exact hgr x (by linarith)
  have hnorm : ∀ j ≤ M, ((M:ℝ)/Λ)^j / 2 ≤ u j := by
    intro j hj
    exact truncated_orthant_L2_lower j M g χ β ρ Λ hM hj hβ hΛ hg hgc hgv
      hmass hsquare hgmoment hχ hc hone hcut
  have hcancel : ∀ j < M, v j ≤ E * (δ * ((M:ℝ)/Λ)^j) := by
    intro j hj
    exact marked_square_coefficient_deletion_bound M j hj g χ G (M:ℝ) Λ B hMP hΛ hB
      hgn hg hgc hgzero hχ hc hmass hsquare hlip
  have hterminal : v M ≤ E * ((M:ℝ)/Λ)^M := by
    exact marked_square_coefficient_terminal_bound M g χ G (M:ℝ) Λ ρ hMP hΛ
      hg hgc hmass hsquare hχ hc hcut
  have hstrict := poisson_moment_strict_gap M α Λ E δ u v hα hΛ hbudget
    (by dsimp [E]; exact integral_nonneg fun x => sq_nonneg _) (by dsimp [δ]; positivity)
    hnorm hcancel hterminal hsmall
  simpa only [poissonCoefficient,w,u,v] using hstrict

#print axioms constructed_test_limiting_gap
end GoldbachEvenClasses
