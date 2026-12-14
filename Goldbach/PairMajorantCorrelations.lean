module
public import Goldbach.PairTheoremTwoCoefficient
@[expose] public section

/-! # Shifted weight correlations and the averaged second moment -/

namespace Goldbach

open Finset Filter
open scoped Topology

/-- Average of a gap function over ordered distinct small primes. -/
noncomputable def distinctSmallPrimeGapMean (h : ℕ) (F : ℕ → ℝ) : ℝ :=
  (1 / ((oddPrimesUpTo h).card : ℝ)^2) *
    ∑ p ∈ oddPrimesUpTo h, ∑ q ∈ oddPrimesUpTo h,
      if p = q then 0 else F ((p : ℤ) - q).natAbs

/-- The correlation of the same large-summand weight at two fixed shifts,
using the even-block length normalization. -/
noncomputable def shiftedWeightCorrelation (X Y : ℝ) (ν : ℕ → ℝ) (p q : ℕ) : ℝ :=
  (1 / Y) * ∑ N ∈ evenBlock X Y, ν (N - p) * ν (N - q)

/-- Expand the actual averaged square into its ordered shifted correlations. -/
theorem blockL2Sq_meanShiftedWeight_eq_correlations (X Y : ℝ)
    (ν : ℕ → ℝ) (h : ℕ) :
    blockL2Sq X Y (meanShiftedWeight ν h) =
      (1 / ((oddPrimesUpTo h).card : ℝ)^2) *
        ∑ p ∈ oddPrimesUpTo h, ∑ q ∈ oddPrimesUpTo h, shiftedWeightCorrelation X Y ν p q := by
  let P := oddPrimesUpTo h
  let K : ℝ := P.card
  let E := evenBlock X Y
  have hrow (N : ℕ) : (∑ p ∈ P, ν (N - p))^2 =
      ∑ p ∈ P, ∑ q ∈ P, ν (N - p) * ν (N - q) := by
    rw [pow_two, sum_mul]
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
  have hsum :
      (∑ N ∈ E, ∑ p ∈ P, ∑ q ∈ P, ν (N - p) * ν (N - q)) =
        ∑ p ∈ P, ∑ q ∈ P, ∑ N ∈ E, ν (N - p) * ν (N - q) := by
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_comm)
  unfold blockL2Sq shiftedWeightCorrelation meanShiftedWeight
  change (1 / Y) * (∑ N ∈ E, ((∑ p ∈ P, ν (N - p)) / K)^2) =
    (1 / K^2) * ∑ p ∈ P, ∑ q ∈ P, (1 / Y) * ∑ N ∈ E, ν (N - p) * ν (N - q)
  simp_rw [div_pow, hrow]
  rw [← sum_div, hsum]
  simp_rw [← mul_sum]
  ring

/-- A uniform off-diagonal correlation error and a separate diagonal
bound control the error in the averaged weight's second moment. -/
theorem blockL2Sq_meanShiftedWeight_sub_gapMean_le (X Y : ℝ)
    (ν : ℕ → ℝ) (h : ℕ) (F : ℕ → ℝ) (ε D : ℝ) (hε : 0 ≤ ε) (_hD : 0 ≤ D)
    (hoff : ∀ p ∈ oddPrimesUpTo h, ∀ q ∈ oddPrimesUpTo h, p ≠ q →
      |shiftedWeightCorrelation X Y ν p q - F ((p : ℤ) - q).natAbs| ≤ ε)
    (hdiag : ∀ p ∈ oddPrimesUpTo h, |shiftedWeightCorrelation X Y ν p p| ≤ D) :
    |blockL2Sq X Y (meanShiftedWeight ν h) - distinctSmallPrimeGapMean h F| ≤
      ε + D / ((oddPrimesUpTo h).card : ℝ) := by
  classical
  let P := oddPrimesUpTo h
  let K : ℝ := P.card
  let err := fun p q => shiftedWeightCorrelation X Y ν p q -
    (if p = q then 0 else F ((p : ℤ) - q).natAbs)
  have hpoint (p q : ℕ) (hp : p ∈ P) (hq : q ∈ P) :
      |err p q| ≤ ε + if q = p then D else 0 := by
    by_cases heq : p = q
    · subst q
      simp only [err, ite_true, sub_zero]
      exact (hdiag p hp).trans (le_add_of_nonneg_left hε)
    · simpa only [err, heq, Ne.symm heq, ite_false, add_zero] using hoff p hp q hq heq
  have herr : |∑ p ∈ P, ∑ q ∈ P, err p q| ≤ K * (K * ε + D) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ p ∈ P, (K * ε + D) := by
        apply sum_le_sum
        intro p hp
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ q ∈ P, (ε + if q = p then D else 0) :=
            sum_le_sum fun q hq => hpoint p q hp hq
          _ = K * ε + D := by
            rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq', ite_eq_left hp]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  rw [blockL2Sq_meanShiftedWeight_eq_correlations, distinctSmallPrimeGapMean, ← mul_sub]
  simp only [← sum_sub_distrib]
  change |(1 / K^2) * ∑ p ∈ P, ∑ q ∈ P, err p q| ≤ ε + D / K
  have hscale : 0 ≤ 1 / K^2 := by positivity
  rw [abs_mul, abs_of_nonneg hscale]
  refine (mul_le_mul_of_nonneg_left herr hscale).trans ?_
  by_cases hK : K = 0
  · simp [hK, hε]
  · exact le_of_eq (by field_simp)

/-- The off-diagonal weight correlations, an (O(log X)) diagonal
bound and the singular-series mean give the exact second moment. -/
theorem tendsto_blockL2Sq_meanShiftedWeight_of_correlations
    (θ : ℝ) (h : ℝ → ℕ) (ν : ℝ → ℕ → ℝ)
    (hμ : Tendsto (fun X : ℝ => ((oddPrimesUpTo (h X)).card : ℝ) / Real.log X) atTop atTop)
    (hoff : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      ∀ p ∈ oddPrimesUpTo (h X), ∀ q ∈ oddPrimesUpTo (h X), p ≠ q →
      |shiftedWeightCorrelation X (X ^ θ) (ν X) p q -
        singularSeries ((p : ℤ) - q).natAbs| ≤ ε)
    (hdiag : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ p ∈ oddPrimesUpTo (h X),
        |shiftedWeightCorrelation X (X ^ θ) (ν X) p p| ≤ C * Real.log X)
    (hgap : Tendsto (fun X : ℝ => distinctSmallPrimeGapMean (h X) singularSeries) atTop
      (𝓝 goldbachConst)) :
    Tendsto (fun X : ℝ => blockL2Sq X (X ^ θ) (meanShiftedWeight (ν X) (h X)))
      atTop (𝓝 goldbachConst) := by
  obtain ⟨C, hC, hdiag⟩ := hdiag
  have hsmall : Tendsto (fun X : ℝ => C * Real.log X / ((oddPrimesUpTo (h X)).card : ℝ))
      atTop (𝓝 0) := by
    have hinv := hμ.inv_tendsto_atTop.const_mul C
    rw [mul_zero] at hinv
    refine hinv.congr fun X => ?_
    change C * (((oddPrimesUpTo (h X)).card : ℝ) / Real.log X)⁻¹ = _
    rw [inv_div, mul_div_assoc]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hthird : 0 < ε / 3 := by positivity
  filter_upwards [hoff (ε / 3) hthird, hdiag, hsmall.eventually (Iio_mem_nhds hthird),
    (Metric.tendsto_nhds.mp hgap) (ε / 3) hthird, eventually_ge_atTop (1 : ℝ)]
    with X hOff hDiag hSmall hGap hX
  have hL := Real.log_nonneg hX
  have herror := blockL2Sq_meanShiftedWeight_sub_gapMean_le X (X ^ θ) (ν X) (h X)
    singularSeries (ε / 3) (C * Real.log X) hthird.le (mul_nonneg hC hL) hOff hDiag
  rw [Real.dist_eq] at hGap ⊢
  exact (abs_sub_le _ (distinctSmallPrimeGapMean (h X) singularSeries) _).trans_lt (by linarith)

/-- Shift correlations give the second-moment component of the
interior-coefficient majorants. The diagonal error vanishes for a
supercritical cutoff. -/
theorem prescribedBlockMajorantsBelow_of_correlations (θ a : ℝ) (h : ℝ → ℕ)
    (hμ : Tendsto (fun X : ℝ => ((oddPrimesUpTo (h X)).card : ℝ) / Real.log X) atTop atTop)
    (hgap : Tendsto (fun X : ℝ => distinctSmallPrimeGapMean (h X) singularSeries) atTop
      (𝓝 goldbachConst))
    (hweights : ∀ c : ℝ, 0 < c → c < a → ∃ ν : ℝ → ℕ → ℝ,
      PrescribedBlockPrimeMajorant θ c h ν ∧
      PrescribedBlockClassMeans θ (fun X => meanShiftedWeight (ν X) (h X)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
        ∀ p ∈ oddPrimesUpTo (h X), ∀ q ∈ oddPrimesUpTo (h X), p ≠ q →
        |shiftedWeightCorrelation X (X ^ θ) (ν X) p q -
          singularSeries ((p : ℤ) - q).natAbs| ≤ ε) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ p ∈ oddPrimesUpTo (h X),
        |shiftedWeightCorrelation X (X ^ θ) (ν X) p p| ≤ C * Real.log X)) :
    PrescribedBlockMajorantsBelow θ a h := by
  intro c hc ha
  obtain ⟨ν, hmajorant, hclasses, hoff, hdiag⟩ := hweights c hc ha
  exact ⟨ν, hmajorant, hclasses,
    tendsto_blockL2Sq_meanShiftedWeight_of_correlations θ h ν hμ hoff hdiag hgap⟩

#print axioms blockL2Sq_meanShiftedWeight_sub_gapMean_le
#print axioms tendsto_blockL2Sq_meanShiftedWeight_of_correlations
#print axioms prescribedBlockMajorantsBelow_of_correlations

end Goldbach
