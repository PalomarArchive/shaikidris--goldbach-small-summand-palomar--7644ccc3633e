module
public import Goldbach.PairMajorantMomentLimit
public import Goldbach.PairMomentUpperComparison
@[expose] public section

/-!
# Upper limit of the prescribed prime-pair moment at logarithmic cutoffs
-/

namespace Goldbach

open Filter Finset
open scoped Topology

/-- The manuscript pair moment has upper limit at most `C/c` under the
majorant inputs and the logarithmic cutoff cap. The right-tail error tends
to zero for every positive block exponent. -/
theorem goldbachPairMoment_limsup_le_of_majorant_and_projection
    {θ c : ℝ} (hθ : 0 < θ) (hc : 0 < c) (h : ℝ → ℕ) (ν : ℝ → ℕ → ℝ)
    (hmajorant : PrescribedBlockPrimeMajorant θ c h ν)
    (hgMix : ∀ w : ℕ, 3 ≤ w →
      Tendsto (fun X : ℝ => (1 / X ^ θ) * ∑ N ∈ evenBlock X (X ^ θ),
        normalizedSmallGoldbachCount X (h X) N * primorialApprox w N)
        atTop (𝓝 (goldbachPartial w)))
    (hUClass : PrescribedBlockClassMeans θ (fun X => meanShiftedWeight (ν X) (h X)))
    (hUSecond : Tendsto (fun X : ℝ => blockL2Sq X (X ^ θ) (meanShiftedWeight (ν X) (h X)))
      atTop (𝓝 goldbachConst))
    (hcutoff : ∀ᶠ X : ℝ in atTop, (h X : ℝ) ≤ (Real.log X)^2) :
    limsup (fun X : ℝ => goldbachPairMoment X (X ^ θ) (h X)) atTop ≤ goldbachConst / c := by
  have herror : Tendsto (fun X : ℝ => (Real.log X)^4 / X ^ θ) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (s := θ) 4 hθ).tendsto_div_nhds_zero
    refine h.congr fun X => ?_
    have hp : Real.log X ^ (4 : ℝ) = Real.log X ^ (4 : ℕ) := Real.rpow_natCast _ 4
    exact congrArg (fun z : ℝ => z / X ^ θ) hp
  have hnonneg : ∀ᶠ X : ℝ in atTop, 0 ≤ goldbachPairMoment X (X ^ θ) (h X) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
    have hY : 0 < X ^ θ := Real.rpow_pos_of_pos (by linarith) _
    unfold goldbachPairMoment
    exact mul_nonneg (by positivity) (sum_nonneg fun d _ =>
      mul_nonneg (Nat.cast_nonneg (smallPrimePairCount (h X) d))
        (Nat.cast_nonneg (blockPrimePairCount X (X ^ θ) d)))
  refine le_of_forall_pos_le_add fun ε hε =>
    limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop hnonneg) ?_
  have hcount := eventually_normalizedSmallGoldbach_secondMoment_le_of_projection hθ hc h ν hmajorant
    hgMix hUClass hUSecond (ε / 2) (by positivity)
  have htail := herror.eventually (Iio_mem_nhds (show 0 < ε / 2 by positivity))
  filter_upwards [hcount, htail, hcutoff, hmajorant, eventually_ge_atTop (2 : ℝ)]
    with X hcX htX hhX hMaj hX
  have hY : 0 < X ^ θ := Real.rpow_pos_of_pos (by linarith) _
  have hcomp := goldbachPairMoment_le_countMoment_add_rightTail X (X ^ θ) (h X) hX hY hMaj.1
  have hboundary : (h X : ℝ) * (Real.log X)^2 / X ^ θ ≤ (Real.log X)^4 / X ^ θ := by
    apply div_le_div_of_nonneg_right _ hY.le
    calc
      _ ≤ (Real.log X)^2 * (Real.log X)^2 := mul_le_mul_of_nonneg_right hhX (sq_nonneg _)
      _ = _ := by ring
  linarith [hboundary.trans htX.le]

theorem goldbachPairMoment_limsup_le_of_majorant
    {θ c : ℝ} (hθ : 0 < θ) (hc : 0 < c) (h : ℝ → ℕ) (ν : ℝ → ℕ → ℝ)
    (hmajorant : PrescribedBlockPrimeMajorant θ c h ν)
    (hgClass : PrescribedBlockClassMeans θ (fun X => normalizedSmallGoldbachCount X (h X)))
    (hUClass : PrescribedBlockClassMeans θ (fun X => meanShiftedWeight (ν X) (h X)))
    (hUSecond : Tendsto (fun X : ℝ => blockL2Sq X (X ^ θ) (meanShiftedWeight (ν X) (h X)))
      atTop (𝓝 goldbachConst))
    (hcutoff : ∀ᶠ X : ℝ in atTop, (h X : ℝ) ≤ (Real.log X)^2) :
    limsup (fun X : ℝ => goldbachPairMoment X (X ^ θ) (h X)) atTop ≤ goldbachConst / c :=
  goldbachPairMoment_limsup_le_of_majorant_and_projection hθ hc h ν hmajorant
    (fun _ hw => tendsto_mixed_primorialApprox_of_classMeans hgClass hw) hUClass hUSecond hcutoff

end Goldbach
