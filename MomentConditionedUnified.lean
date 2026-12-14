module
public import MomentConditionedConvergence
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

theorem choose_le_double_power (n j : ℕ) : n.choose j ≤ n^(j+j) := by
  by_cases hn : n = 0
  · subst n
    cases j <;> simp
  · exact (Nat.choose_le_pow n j).trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn) (Nat.le_add_right j j))

theorem conditioned_progression_error_nonneg (s N : ℕ) (P : Finset ℕ) (Y L : ℝ)
    (hY : 0 ≤ Y) : 0 ≤ conditionedProgressionError s N P Y L := by
  dsimp [conditionedProgressionError]
  apply div_nonneg _ (div_nonneg hY (by positivity))
  apply Finset.sum_nonneg
  intro q hq
  exact mul_nonneg (by positivity) (maxReducedProgressionError_nonneg P Y _)

/-- The diagonal saving follows from the equal-dimension off-diagonal saving;
no independent diagonal progression assumption is required. -/
theorem conditioned_diagonal_progression_of_pair_saving
    (j : ℕ) (J : ℝ → Finset ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ) (Y : ℝ → ℝ)
    (hY : ∀ᶠ L : ℝ in atTop, 0 ≤ Y L)
    (hpair : Tendsto (fun L : ℝ => ((J L).card : ℝ)^(j+j) *
      conditionedProgressionError (j+j) (N L) (P L) (Y L) L) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ => (((J L).card.choose j : ℕ):ℝ) *
      conditionedProgressionError (j+j) (N L) (P L) (Y L) L) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ hpair
  filter_upwards [hY] with L hYL
  have he := conditioned_progression_error_nonneg (j+j) (N L) (P L) (Y L) L hYL
  have hc : (((J L).card.choose j : ℕ):ℝ) ≤ ((J L).card : ℝ)^(j+j) := by
    exact_mod_cast choose_le_double_power (J L).card j
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) he)]
  exact mul_le_mul_of_nonneg_right hc he

theorem conditioned_second_moment_of_pair_savings
    (M : ℕ) (w χ : ℝ → ℝ) (ρ r C₀ : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (N : ℝ → ℕ)
    (P : ℝ → Finset ℕ) (Y : ℝ → ℝ) (b : ℝ → ℕ)
    (hbase : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ a ∈ J L, shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L) a) ∧
      (∀ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
        ∀ a ∈ J L, (n:ℤ)+a ≠ 0))
    (hdata : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ L^2 ∧
      (∀ a ∈ J L, a ≠ 0 ∧ |a| ≤ D L) ∧
      Real.exp ((ρ+ρ)*L) ≤ (N L)*(N L) ∧ 0 < Y L ∧
      (∀ p ∈ P L, p.Prime ∧ N L*N L < p) ∧
      b L < primorial (smallRadiusCutoff L) ∧
      (b L).Coprime (primorial (smallRadiusCutoff L)) ∧
      (J L).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀)
    (hoff : ∀ j ≤ M, ∀ k ≤ M, Tendsto (fun L : ℝ => ((J L).card : ℝ)^(j+k) *
      conditionedProgressionError (j+k) (N L) (P L) (Y L) L) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ =>
      (∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
        Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) /
          (Y L / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) -
      ∑ j ∈ Finset.range (M+1), conditionedClassMain M j w χ (J L) L) atTop (𝓝 0) := by
  apply conditioned_second_moment_of_progression_errors M w χ ρ r C₀ hρ hr hC₀ hw hwcompact hχ hcut hvanish J D N P Y b hbase hdata
  · intro j hj
    apply conditioned_diagonal_progression_of_pair_saving j J N P Y
    · filter_upwards [hdata] with L hd
      exact hd.2.2.2.2.2.1.le
    · exact hoff j hj j hj
  · exact hoff

#print axioms conditioned_second_moment_of_pair_savings
#print axioms choose_le_double_power
#print axioms conditioned_progression_error_nonneg
#print axioms conditioned_diagonal_progression_of_pair_saving
end PrimeShifts
