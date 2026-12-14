module
public import MomentMixedDiagonalAggregate
public import MomentDeletionIntegrable
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory Set Filter
open scoped ContDiff Topology

theorem marked_square_coefficient_deletion_bound (M j : ℕ) (hj : j < M)
    (g χ G : ℝ → ℝ) (K Λ B : ℝ) (hK : 0 < K) (hΛ : 0 < Λ) (hB : 0 ≤ B)
    (hg : ∀ u, 0 ≤ g u) (hgs : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgzero : ∀ u, u < 0 → g u = 0)
    (hχ : ContDiff ℝ ∞ χ) (hχbound : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hmass : ∫ u, g u = Real.sqrt Λ) (hsquare : ∫ u, (g u)^2 = 1)
    (hlip : ∀ s t, |χ s - χ t| ≤ B * |s-t|) :
    let w := fun u : ℝ => K / Real.sqrt Λ * g (K*u)
    markedSquareCoefficient M j w χ G ≤
      (∫ x : ℝ in Ioi 0, (deriv G x)^2) *
        (((B / (K*Real.sqrt Λ)) * ∫ u, |u| * g u)^2 * (K/Λ)^j) := by
  classical
  let w : ℝ → ℝ := fun u => K / Real.sqrt Λ * g (K*u)
  let f : (n : ℕ) → (Fin n → ℝ) → ℝ :=
    fun n v => (-1:ℝ)^n * χ (∑ i, v i) * ∏ i, w (v i)
  have hf (n : ℕ) (hn : n ≤ M) (v : Fin n → ℝ) :
      lightTruncatedSimplexIntegrand M n w χ v = f n v := by
    simp [lightTruncatedSimplexIntegrand, hn, f]
  have hzero (t : Fin j → ℝ) (x : ℝ) (hx : x < 0) : f (j+1) (Fin.snoc t x) = 0 := by
    have hw : w x = 0 := by simp [w, hgzero (K*x) (mul_neg_of_pos_of_neg hK hx)]
    dsimp [f]
    let tx : Fin (j+1) → ℝ := Fin.snoc t x
    have hp : (∏ i : Fin (j+1), w (tx i)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ (Fin.last j))
      simpa [tx] using hw
    change (-1:ℝ)^(j+1) * χ (∑ i, tx i) * (∏ i, w (tx i)) = 0
    rw [hp, mul_zero]
  have hint (t : Fin j → ℝ) :
      (∫ x in Ici (0:ℝ), f (j+1) (Fin.snoc t x)) = ∫ x, f (j+1) (Fin.snoc t x) := by
    rw [← integral_indicator measurableSet_Ici]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : 0 ≤ x
    · simp [hx]
    · have hx' : x < 0 := lt_of_not_ge hx
      simp [hx, hzero t x hx']
  have hpoint (t : Fin j → ℝ) :
      (lightTruncatedSimplexIntegrand M j w χ t +
        ∫ x in Ici (0:ℝ), lightTruncatedSimplexIntegrand M (j+1) w χ (Fin.snoc t x))^2 =
      (f j t + ∫ x, f (j+1) (Fin.snoc t x))^2 := by
    simp_rw [hf j (Nat.le_of_lt hj), hf (j+1) (Nat.succ_le_iff.mpr hj), hint]
  have hi : Integrable (fun t : Fin j → ℝ => (f j t + ∫ x, f (j+1) (Fin.snoc t x))^2) :=
    scaled_simplex_deletion_integrable j g χ K Λ hK hgs hgc hχ.continuous hχbound
  have hs := scaled_simplex_deletion_L2_unconditional_integrability j g χ K Λ B hK hΛ hB hg hgs hgc hχ hχbound hmass hsquare hlip
  change markedSquareCoefficient M j w χ G ≤ _
  unfold markedSquareCoefficient
  apply mul_le_mul_of_nonneg_left _ (integral_nonneg fun x => sq_nonneg _)
  simp_rw [hpoint]
  exact (setIntegral_le_integral hi (Filter.Eventually.of_forall fun t => sq_nonneg _)).trans hs

#print axioms marked_square_coefficient_deletion_bound
end PrimeShifts
