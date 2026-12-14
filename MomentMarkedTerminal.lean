module
public import MomentMarkedCancellation
public import MomentTestL2
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory Set Filter
open scoped ContDiff Topology

/-- At the truncation boundary the next test is zero, so only the
ordinary L² norm remains. -/
theorem marked_square_coefficient_terminal_bound (M : ℕ)
    (g χ G : ℝ → ℝ) (K Λ ρ : ℝ) (hK : 0 < K) (hΛ : 0 < Λ)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hmass : ∫ u, g u = Real.sqrt Λ) (hsquare : ∫ u, (g u)^2 = 1)
    (hχ : ContDiff ℝ ∞ χ) (hχbound : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) :
    let w := fun u : ℝ => K / Real.sqrt Λ * g (K*u)
    markedSquareCoefficient M M w χ G ≤
      (∫ x : ℝ in Ioi 0, (deriv G x)^2) * (K/Λ)^M := by
  classical
  let w : ℝ → ℝ := fun u => K / Real.sqrt Λ * g (K*u)
  let f : (Fin M → ℝ) → ℝ := fun t =>
    (-1:ℝ)^M * χ (∑ i, t i) * ∏ i, w (t i)
  have hw : ContDiff ℝ ∞ w := contDiff_const.mul (hg.comp (contDiff_const.mul contDiff_id))
  have hwc : HasCompactSupport w := by
    have hc : HasCompactSupport (fun u : ℝ => g (K*u)) := by
      simpa only [smul_eq_mul] using hgc.comp_smul (ne_of_gt hK)
    exact hc.mul_left
  have hf := smooth_simplex_test_family M w χ ρ hw hwc hχ hcut
  have hfc : HasCompactSupport (fun t => (f t)^2) := by
    have hh : HasCompactSupport (fun t => f t * f t) := hf.2.1.mul_right
    simpa only [pow_two] using hh
  have hi : Integrable (fun t => (f t)^2) :=
    (hf.1.continuous.pow 2).integrable_of_hasCompactSupport hfc
  have hs := scaled_simplex_test_L2_upper M g χ K Λ ρ hK hΛ hg hgc hmass hsquare hχ hχbound hcut
  change markedSquareCoefficient M M w χ G ≤ _
  unfold markedSquareCoefficient
  apply mul_le_mul_of_nonneg_left _ (integral_nonneg fun x => sq_nonneg _)
  simp only [lightTruncatedSimplexIntegrand, le_refl, ite_true, Nat.not_succ_le_self,
    ite_false, integral_zero, add_zero]
  exact (setIntegral_le_integral hi (Filter.Eventually.of_forall fun t => sq_nonneg _)).trans hs

#print axioms marked_square_coefficient_terminal_bound
end PrimeShifts
