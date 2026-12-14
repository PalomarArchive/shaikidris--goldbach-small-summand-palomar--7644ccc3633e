module
public import Goldbach.PairMajorantCorrelations
public import Goldbach.PairCountResidues
@[expose] public section

/-!
# Full-block weight correlations and the even-block second moment

S5 controls the correlation over the full translated interval. On the even
block both shifts are odd, so the translated argument is odd. Positivity
gives the upper comparison. The class means give the lower moment.
-/

namespace Goldbach

open Finset Filter
open scoped Topology

/-- The correlation over all integer totals, with both summands taken
from the same large-summand weight. -/
noncomputable def fullShiftedWeightCorrelation (X Y : ℝ) (ν : ℕ → ℝ) (p q : ℕ) : ℝ :=
  (1 / Y) * ∑ N ∈ intBlock X Y, ν (N - p) * ν (N - q)

theorem shiftedWeightCorrelation_le_fullShiftedWeightCorrelation (X Y : ℝ)
    (ν : ℕ → ℝ) (p q : ℕ) (hY : 0 ≤ Y) (hν : ∀ n, 0 ≤ ν n) :
    shiftedWeightCorrelation X Y ν p q ≤ fullShiftedWeightCorrelation X Y ν p q := by
  unfold shiftedWeightCorrelation fullShiftedWeightCorrelation
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun N _ _ => mul_nonneg (hν _) (hν _)))
    (one_div_nonneg.mpr hY)

/-- The translation `N ↦ N - p` takes the prescribed full block
to the corresponding shifted block with the same endpoints. -/
theorem sum_intBlock_shift (X Y : ℝ) (p : ℕ) (hp : (p : ℝ) ≤ X)
    (hY : 0 ≤ Y) (f : ℕ → ℝ) :
    (∑ N ∈ intBlock X Y, f (N - p)) = ∑ n ∈ intBlock (X - p) Y, f n := by
  have hlow : ⌊X - (p : ℝ)⌋₊ + p = ⌊X⌋₊ := by
    rw [← Nat.floor_add_natCast (sub_nonneg.mpr hp)]
    congr 1
    ring
  have hhigh : ⌊X - (p : ℝ) + Y⌋₊ + p = ⌊X + Y⌋₊ := by
    rw [← Nat.floor_add_natCast (by linarith : 0 ≤ X - (p : ℝ) + Y)]
    congr 1
    ring
  apply sum_nbij' (fun N => N - p) (fun n => n + p)
  · intro N hN
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hN
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro n hn
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hn
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro N hN
    have hl := (mem_Ioc.mp hN).1
    omega
  · intro n _
    exact Nat.add_sub_cancel n p
  · intro N _
    rfl

/-- The full correlation is the one-shift expression on (I-q) when
(ple q), with the positive gap (q-p). -/
theorem fullShiftedWeightCorrelation_eq_translate (X Y : ℝ) (ν : ℕ → ℝ) (p q : ℕ)
    (hpq : p ≤ q) (hq : (q : ℝ) ≤ X) (hY : 0 ≤ Y) :
    fullShiftedWeightCorrelation X Y ν p q =
      (1 / Y) * ∑ n ∈ intBlock (X - q) Y, ν (n + (q - p)) * ν n := by
  unfold fullShiftedWeightCorrelation
  rw [← sum_intBlock_shift X Y q hq hY]
  congr 1
  apply sum_congr rfl
  intro N hN
  have hNlo := (mem_Ioc.mp hN).1
  have hfloor : q ≤ ⌊X⌋₊ := Nat.le_floor hq
  rw [show N - p = (N - q) + (q - p) by omega]

/-- For nonnegative weights, a uniform full-block off-diagonal upper
bound and diagonal bound give the even-block square upper bound. -/
theorem blockL2Sq_meanShiftedWeight_le_fullCorrelationGapMean (X Y : ℝ)
    (ν : ℕ → ℝ) (h : ℕ) (F : ℕ → ℝ) (ε D : ℝ)
    (hε : 0 ≤ ε) (hY : 0 ≤ Y) (hν : ∀ n, 0 ≤ ν n)
    (hoff : ∀ p ∈ oddPrimesUpTo h, ∀ q ∈ oddPrimesUpTo h, p ≠ q →
      fullShiftedWeightCorrelation X Y ν p q - F ((p : ℤ) - q).natAbs ≤ ε)
    (hdiag : ∀ p ∈ oddPrimesUpTo h, fullShiftedWeightCorrelation X Y ν p p ≤ D) :
    blockL2Sq X Y (meanShiftedWeight ν h) ≤
      distinctSmallPrimeGapMean h F + ε + D / ((oddPrimesUpTo h).card : ℝ) := by
  classical
  let P := oddPrimesUpTo h
  let K : ℝ := P.card
  let S := fun p q : ℕ => if p = q then (0 : ℝ) else F ((p : ℤ) - q).natAbs
  let err := fun p q => shiftedWeightCorrelation X Y ν p q - S p q
  have hbound (p q : ℕ) (hp : p ∈ P) (hq : q ∈ P) :
      err p q ≤ ε + if q = p then D else 0 := by
    have hc := shiftedWeightCorrelation_le_fullShiftedWeightCorrelation X Y ν p q hY hν
    by_cases heq : p = q
    · subst q
      simp only [err, S, ite_true, sub_zero]
      linarith [hdiag p hp]
    · simp only [err, S, heq, Ne.symm heq, ite_false, add_zero]
      linarith [hoff p hp q hq heq]
  have hsum : (∑ p ∈ P, ∑ q ∈ P, err p q) ≤ K * (K * ε + D) := by
    calc
      _ ≤ ∑ p ∈ P, ∑ q ∈ P, (ε + if q = p then D else 0) :=
        sum_le_sum fun p hp => sum_le_sum fun q hq => hbound p q hp hq
      _ = ∑ _p ∈ P, (K * ε + D) := by
        apply sum_congr rfl
        intro p hp
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq', ite_eq_left hp]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  rw [blockL2Sq_meanShiftedWeight_eq_correlations]
  by_cases hK : K = 0
  · simpa [distinctSmallPrimeGapMean, K, P, hK] using hε
  · have hle := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / K^2 by positivity)
    have hright : (1 / K^2) * (K * (K * ε + D)) = ε + D / K := by field_simp
    rw [hright] at hle
    have hdiff : (1 / K^2) * (∑ p ∈ P, ∑ q ∈ P, err p q) =
        (1 / K^2) * (∑ p ∈ P, ∑ q ∈ P, shiftedWeightCorrelation X Y ν p q) -
          distinctSmallPrimeGapMean h F := by
      simp only [err, S, sum_sub_distrib, mul_sub, distinctSmallPrimeGapMean, K, P]
    rw [hdiff] at hle
    change (1 / K^2) * (∑ p ∈ P, ∑ q ∈ P, shiftedWeightCorrelation X Y ν p q) ≤ _
    change distinctSmallPrimeGapMean h F + ε + D / K ≥ _
    linarith

private theorem twice_mixed_sub_sq_le (X Y : ℝ) (hY : 0 ≤ Y) (U F : ℕ → ℝ) :
    2 * ((1 / Y) * ∑ n ∈ evenBlock X Y, U n * F n) - blockL2Sq X Y F ≤ blockL2Sq X Y U := by
  have h :
      (∑ n ∈ evenBlock X Y, 2 * (U n * F n)) ≤
        ∑ n ∈ evenBlock X Y, ((U n)^2 + (F n)^2) := by
    apply sum_le_sum
    intro n _
    nlinarith [sq_nonneg (U n - F n)]
  rw [← mul_sum, sum_add_distrib] at h
  have hh := mul_le_mul_of_nonneg_left h (one_div_nonneg.mpr hY)
  unfold blockL2Sq
  linarith

/-- The full-block upper correlations and shifted-weight class means
give the even-block second moment, with a vanishing diagonal. -/
theorem tendsto_blockL2Sq_meanShiftedWeight_of_fullCorrelations
    {θ : ℝ} (hθ : 0 < θ) (h : ℝ → ℕ) (ν : ℝ → ℕ → ℝ)
    (hμ : Tendsto (fun X : ℝ => ((oddPrimesUpTo (h X)).card : ℝ) / Real.log X) atTop atTop)
    (hν : ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, 0 ≤ ν X n)
    (hclass : PrescribedBlockClassMeans θ (fun X => meanShiftedWeight (ν X) (h X)))
    (hoff : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      ∀ p ∈ oddPrimesUpTo (h X), ∀ q ∈ oddPrimesUpTo (h X), p ≠ q →
      fullShiftedWeightCorrelation X (X ^ θ) (ν X) p q -
        singularSeries ((p : ℤ) - q).natAbs ≤ ε)
    (hdiag : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ p ∈ oddPrimesUpTo (h X),
        fullShiftedWeightCorrelation X (X ^ θ) (ν X) p p ≤ C * Real.log X)
    (hgap : Tendsto (fun X : ℝ => distinctSmallPrimeGapMean (h X) singularSeries) atTop
      (𝓝 goldbachConst)) :
    Tendsto (fun X : ℝ => blockL2Sq X (X ^ θ) (meanShiftedWeight (ν X) (h X)))
      atTop (𝓝 goldbachConst) := by
  obtain ⟨C, _, hdiag⟩ := hdiag
  have hsmall : Tendsto (fun X : ℝ => C * Real.log X / ((oddPrimesUpTo (h X)).card : ℝ))
      atTop (𝓝 0) := by
    have hinv := hμ.inv_tendsto_atTop.const_mul C
    rw [mul_zero] at hinv
    refine hinv.congr fun X => ?_
    change C * (((oddPrimesUpTo (h X)).card : ℝ) / Real.log X)⁻¹ = _
    rw [inv_div, mul_div_assoc]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨w₀, hw₀⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp tendsto_goldbachPartial) (ε / 2) (by positivity))
  let w := max w₀ 3
  have hw : 3 ≤ w := le_max_right _ _
  have hwclose := hw₀ w (le_max_left _ _)
  let U := fun X => meanShiftedWeight (ν X) (h X)
  let F := primorialApprox w
  have hmix := tendsto_mixed_primorialApprox_of_classMeans hclass hw
  have hsq := tendsto_blockL2Sq_primorialApprox hθ hw
  have hlow := (hmix.const_mul 2).sub hsq
  rw [show 2 * goldbachPartial w - goldbachPartial w = goldbachPartial w by ring] at hlow
  filter_upwards [hν, hoff (ε / 3) hthird, hdiag,
    hsmall.eventually (Iio_mem_nhds hthird), (Metric.tendsto_nhds.mp hgap) (ε / 3) hthird,
    (Metric.tendsto_nhds.mp hlow) (ε / 2) (by positivity), eventually_gt_atTop (0 : ℝ)]
    with X hNX hOff hDiag hSmall hGap hLow hX
  have hY : 0 < X ^ θ := Real.rpow_pos_of_pos hX θ
  have hup := blockL2Sq_meanShiftedWeight_le_fullCorrelationGapMean X (X ^ θ) (ν X) (h X)
    singularSeries (ε / 3) (C * Real.log X) hthird.le hY.le hNX hOff hDiag
  have hLB := twice_mixed_sub_sq_le X (X ^ θ) hY.le (U X) F
  rw [Real.dist_eq] at hGap hLow hwclose ⊢
  rw [abs_lt] at hGap hLow hwclose ⊢
  constructor
  · change -ε < blockL2Sq X (X ^ θ) (U X) - goldbachConst
    have hmixLower : -(ε / 2) <
        2 * ((1 / X ^ θ) * ∑ N ∈ evenBlock X (X ^ θ), U X N * F N) -
          blockL2Sq X (X ^ θ) F - goldbachPartial w := hLow.1
    linarith [hmixLower, hwclose.1, hLB]
  · linarith [hGap.2]

#print axioms shiftedWeightCorrelation_le_fullShiftedWeightCorrelation
#print axioms sum_intBlock_shift
#print axioms fullShiftedWeightCorrelation_eq_translate
#print axioms blockL2Sq_meanShiftedWeight_le_fullCorrelationGapMean
#print axioms tendsto_blockL2Sq_meanShiftedWeight_of_fullCorrelations

end Goldbach
