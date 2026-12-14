module
public import Goldbach.PairMajorantClassMeans
public import Goldbach.PairPositiveMajorant
public import Mathlib.Order.LiminfLimsup
@[expose] public section

/-!
# Asymptotic Goldbach moment transfer from class means and a prime majorant
-/

namespace Goldbach

open Filter Finset
open scoped Topology

/-- A nonnegative weight dominates the primes in the enlarged block, at
the actual cutoff of the representation count. -/
def PrescribedBlockPrimeMajorant (θ c : ℝ) (h : ℝ → ℕ) (ν : ℝ → ℕ → ℝ) : Prop :=
  ∀ᶠ X : ℝ in atTop, 3 ≤ h X ∧ (h X : ℝ) ≤ X ∧ (∀ q, 0 ≤ ν X q) ∧
    ∀ q ∈ PrimeShifts.primesInBlock (X - h X) (X ^ θ + h X), c * Real.log X ≤ ν X q

private theorem mul_blockL2Sq_le_of_pointwise
    {X Y c : ℝ} {g U : ℕ → ℝ} (hY : 0 < Y) (hc : 0 ≤ c)
    (hg : ∀ N ∈ evenBlock X Y, 0 ≤ g N) (hdom : ∀ N ∈ evenBlock X Y, c * g N ≤ U N) :
    c^2 * blockL2Sq X Y g ≤ blockL2Sq X Y U := by
  have hsum : c^2 * (∑ N ∈ evenBlock X Y, (g N)^2) ≤ ∑ N ∈ evenBlock X Y, (U N)^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro N hN
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hc (hg N hN)) (hdom N hN) 2
  unfold blockL2Sq
  calc
    _ = (1 / Y) * (c^2 * ∑ N ∈ evenBlock X Y, (g N)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Every positive tolerance in the upper count-moment bound holds eventually
from the prime majorant, the residue means and the majorant's second moment.
The primorial width is chosen before the eventual bound in the base point. -/
theorem eventually_normalizedSmallGoldbach_secondMoment_le_of_projection
    {θ c : ℝ} (hθ : 0 < θ) (hc : 0 < c) (h : ℝ → ℕ) (ν : ℝ → ℕ → ℝ)
    (hmajorant : PrescribedBlockPrimeMajorant θ c h ν)
    (hgMix : ∀ w : ℕ, 3 ≤ w →
      Tendsto (fun X : ℝ => (1 / X ^ θ) * ∑ N ∈ evenBlock X (X ^ θ),
        normalizedSmallGoldbachCount X (h X) N * primorialApprox w N)
        atTop (𝓝 (goldbachPartial w)))
    (hUClass : PrescribedBlockClassMeans θ (fun X => meanShiftedWeight (ν X) (h X)))
    (hUSecond : Tendsto (fun X : ℝ => blockL2Sq X (X ^ θ) (meanShiftedWeight (ν X) (h X)))
      atTop (𝓝 goldbachConst)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      blockL2Sq X (X ^ θ) (normalizedSmallGoldbachCount X (h X)) ≤ goldbachConst / c + ε := by
  let g := fun X => normalizedSmallGoldbachCount X (h X)
  let U := fun X => meanShiftedWeight (ν X) (h X)
  let B := fun X : ℝ => blockL2Sq X (X ^ θ) (g X)
  let K := (goldbachConst + 1) / c^2
  have hK : 0 < K := div_pos (by linarith [goldbachConst_pos]) (sq_pos_of_pos hc)
  let η := ε * c / (4 * (Real.sqrt K + 1))
  have hη : 0 < η := by dsimp only [η]; positivity
  have hbudget : Real.sqrt K * η ≤ ε * c / 4 := by
    calc
      _ ≤ (Real.sqrt K + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
      _ = _ := by
        dsimp only [η]
        field_simp [show Real.sqrt K + 1 ≠ 0 by positivity]
  have hCw := tendsto_goldbachPartial.eventually
    (Iio_mem_nhds (show goldbachConst < goldbachConst + ε * c / 4 by linarith [mul_pos hε hc]))
  have hgap := (tendsto_const_nhds (x := goldbachConst)).sub tendsto_goldbachPartial
  rw [sub_self] at hgap
  have hwSmall := hgap.eventually (Iio_mem_nhds (sq_pos_of_pos hη))
  obtain ⟨w, hw, hwC, hwGap⟩ := ((eventually_ge_atTop (3 : ℕ)).and (hCw.and hwSmall)).exists
  have hmix := (hgMix w hw).eventually
    (Iio_mem_nhds (show goldbachPartial w < goldbachConst + ε * c / 2 by
      change goldbachPartial w < goldbachConst + ε * c / 4 at hwC
      linarith [mul_pos hε hc]))
  have herror := (tendsto_blockL2Sq_sub_primorialApprox_of_classMeans hθ hUClass hUSecond hw).eventually
    (Iio_mem_nhds hwGap)
  have hbounded := hUSecond.eventually (Iio_mem_nhds (show goldbachConst < goldbachConst + 1 by linarith))
  filter_upwards [hmajorant, hmix, herror, hbounded, eventually_ge_atTop (1 : ℝ)]
    with X hMaj hMix hErr hBound hX
  obtain ⟨hh, hhX, hν, hprime⟩ := hMaj
  let Y := X ^ θ
  have hY : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
  have hgn : ∀ N ∈ evenBlock X Y, 0 ≤ g X N := by
    intro N _
    dsimp only [g, normalizedSmallGoldbachCount]
    exact mul_nonneg (div_nonneg (Real.log_nonneg hX) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hdom := mul_blockL2Sq_le_of_pointwise hY hc.le hgn
    (fun N hN => normalizedSmallGoldbachCount_le_shiftedWeight X Y c (h X) (ν X) hh hhX hν hprime N hN)
  have hB : B X ≤ K := by
    apply (le_div_iff₀ (sq_pos_of_pos hc)).2
    rw [mul_comm]
    exact hdom.trans hBound.le
  have hnorm : Real.sqrt (B X) ≤ Real.sqrt K := Real.sqrt_le_sqrt hB
  have hdefect : Real.sqrt (blockL2Sq X Y (fun N => U X N - primorialApprox w N)) ≤ η := by
    exact (Real.sqrt_le_sqrt hErr.le).trans_eq (Real.sqrt_sq hη.le)
  have hprod :=
    (mul_le_mul hnorm hdefect (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans hbudget
  have hfinite := normalizedSmallGoldbach_secondMoment_le_shiftedWeight X Y c (h X) (ν X)
    (primorialApprox w) hX hY hh hhX hν hprime
  have hfinal : c * B X ≤ goldbachConst + ε * c := by
    change (1 / Y) * (∑ N ∈ evenBlock X Y, g X N * primorialApprox w N) <
      goldbachConst + ε * c / 2 at hMix
    change c * B X ≤ (1 / Y) * (∑ N ∈ evenBlock X Y, g X N * primorialApprox w N) +
      Real.sqrt (B X) * Real.sqrt (blockL2Sq X Y (fun N => U X N - primorialApprox w N)) at hfinite
    linarith [mul_pos hε hc]
  calc
    _ ≤ (goldbachConst + ε * c) / c := (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hfinal)
    _ = _ := by rw [add_div, mul_div_cancel_right₀ _ hc.ne']

theorem eventually_normalizedSmallGoldbach_secondMoment_le
    {θ c : ℝ} (hθ : 0 < θ) (hc : 0 < c) (h : ℝ → ℕ) (ν : ℝ → ℕ → ℝ)
    (hmajorant : PrescribedBlockPrimeMajorant θ c h ν)
    (hgClass : PrescribedBlockClassMeans θ (fun X => normalizedSmallGoldbachCount X (h X)))
    (hUClass : PrescribedBlockClassMeans θ (fun X => meanShiftedWeight (ν X) (h X)))
    (hUSecond : Tendsto (fun X : ℝ => blockL2Sq X (X ^ θ) (meanShiftedWeight (ν X) (h X)))
      atTop (𝓝 goldbachConst)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      blockL2Sq X (X ^ θ) (normalizedSmallGoldbachCount X (h X)) ≤ goldbachConst / c + ε :=
  eventually_normalizedSmallGoldbach_secondMoment_le_of_projection hθ hc h ν hmajorant
    (fun _ hw => tendsto_mixed_primorialApprox_of_classMeans hgClass hw) hUClass hUSecond ε hε

/-- The upper Goldbach second-moment limit from the prime majorant,
the fixed-class means and the majorant's second moment. -/
theorem normalizedSmallGoldbach_limsup_secondMoment_le
    {θ c : ℝ} (hθ : 0 < θ) (hc : 0 < c) (h : ℝ → ℕ) (ν : ℝ → ℕ → ℝ)
    (hmajorant : PrescribedBlockPrimeMajorant θ c h ν)
    (hgClass : PrescribedBlockClassMeans θ (fun X => normalizedSmallGoldbachCount X (h X)))
    (hUClass : PrescribedBlockClassMeans θ (fun X => meanShiftedWeight (ν X) (h X)))
    (hUSecond : Tendsto (fun X : ℝ => blockL2Sq X (X ^ θ) (meanShiftedWeight (ν X) (h X)))
      atTop (𝓝 goldbachConst)) :
    limsup (fun X : ℝ => blockL2Sq X (X ^ θ) (normalizedSmallGoldbachCount X (h X))) atTop ≤
      goldbachConst / c := by
  have hnonneg : ∀ᶠ X : ℝ in atTop,
      0 ≤ blockL2Sq X (X ^ θ) (normalizedSmallGoldbachCount X (h X)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    unfold blockL2Sq
    exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => sq_nonneg _))
  refine le_of_forall_pos_le_add fun ε hε => limsup_le_of_le
    (isCoboundedUnder_le_of_eventually_le atTop hnonneg) ?_
  exact eventually_normalizedSmallGoldbach_secondMoment_le hθ hc h ν
    hmajorant hgClass hUClass hUSecond ε hε

end Goldbach
