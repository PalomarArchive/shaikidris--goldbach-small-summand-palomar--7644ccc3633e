module
public import PrimorialManuscriptCutoff
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- In the small-radius regime, the exponential radius bound is automatic. -/
theorem compact_test_small_radius_density_little_o_no_exp {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F) :
    ∃ W : 𝓢((Fin m → ℝ), ℂ), ∀ ε : ℝ, 0 < ε →
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin m → ℤ) (D : ℤ),
      1 ≤ D → (D : ℝ) ≤ L^2 →
      (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      let K := smallRadiusCutoff L
      let B : ℂ := ((primorial K : ℂ) / (Nat.totient (primorial K) : ℂ)) ^ (shiftValues h).card
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      ‖(∑' d : Fin m → ℕ, if ∀ i, (d i).Coprime (primorial K) then
        ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (primeTupleDensity h d : ℂ)) *
          F (WithLp.toLp 2 (fun i => Real.log (d i) / L)) else 0) -
        (scale*B) * ∫ y, W y * repeatedCoordinateKernel h y‖ ≤ ‖scale*B‖ * ε := by
  classical
  obtain ⟨W,hW⟩ := compact_test_small_radius_density_little_o F hcompact hsmooth
  refine ⟨W, ?_⟩
  intro ε hε
  filter_upwards [hW ε hε, (Real.tendsto_exp_div_pow_atTop 2).eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℝ)] with L hWL hexp hL
  intro h D hD hDle hshift hbound
  have hL0 : 0 < L := by linarith
  have hexp' : L^2 ≤ Real.exp L := (one_le_div (pow_pos hL0 2)).mp hexp
  exact hWL h D hD (hDle.trans hexp') hDle hshift hbound

#print axioms compact_test_small_radius_density_little_o_no_exp
end PrimeShifts
