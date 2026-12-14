module
public import Goldbach.PairMajorantMomentLimit
public import Goldbach.PairMajorantCounting
public import Mathlib.Data.Nat.Periodic
@[expose] public section

/-!
# Asymptotic lower proportion above a small Goldbach threshold
-/

namespace Goldbach

open Filter Finset
open scoped Topology

private theorem eventually_primorialApprox_lower :
    ∀ᶠ w : ℕ in atTop, 3 ≤ w ∧ ∀ n : ℕ, Even n → twinPrimeConst ≤ primorialApprox w n := by
  have hpartial := tendsto_twinPrimePartial.eventually
    (Ioi_mem_nhds (show twinPrimeConst / 2 < twinPrimeConst by linarith [twinPrimeConst_pos]))
  filter_upwards [eventually_ge_atTop 3, hpartial] with w hw hp
  refine ⟨hw, fun n hn => ?_⟩
  have hprod : twinPrimePartial w ≤
      ∏ p ∈ (range w).filter (fun p => p.Prime ∧ 2 < p), primorialLocalFactor p n := by
    unfold twinPrimePartial
    apply prod_le_prod₀
    · intro p hmem
      have hpR : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hmem).2.2
      apply sub_nonneg.mpr
      apply (div_le_iff₀ (sq_pos_of_pos (show 0 < (p : ℝ) - 1 by linarith))).2
      nlinarith [sq_nonneg ((p : ℝ) - 2)]
    · intro p hmem
      have hpR : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hmem).2.2
      unfold primorialLocalFactor
      split_ifs
      · exact (sub_le_self _ (by positivity)).trans
          ((le_div_iff₀ (show 0 < (p : ℝ) - 1 by linarith)).2 (by linarith))
      · exact le_rfl
  rw [primorialApprox_eq_localProd hw hn]
  linarith

/-- The count's inverse-profile mean follows from its fixed-class means. -/
theorem tendsto_inverse_primorial_mean {θ : ℝ} {v : ℝ → ℕ → ℝ}
    (hclasses : PrescribedBlockClassMeans θ v) {w : ℕ} (hw : 3 ≤ w)
    (hF : ∀ n : ℕ, Even n → 0 < primorialApprox w n) :
    Tendsto (fun X : ℝ => (1 / X ^ θ) * ∑ N ∈ evenBlock X (X ^ θ),
        v X N / primorialApprox w N) atTop (𝓝 (1 / 2)) := by
  let W := primorial w
  let F := primorialApprox w
  have hpos : 0 < (W : ℝ) := Nat.cast_pos.mpr (primorial_pos w)
  have hper : Function.Periodic F W := primorialApprox_periodic w
  have hlimit := tendsto_weighted_mean_of_classMeans hclasses hw (fun n => (F n)⁻¹)
    (fun n => congrArg (fun z : ℝ => z⁻¹) (hper.map_mod_nat n).symm)
  have heven := primorial_even hw
  have hdiv : (((W / 2 : ℕ) : ℝ)) = (W : ℝ) / 2 := by
    apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).2
    obtain ⟨k, hk⟩ := (show Even W from heven)
    exact_mod_cast (show W / 2 * 2 = W by omega)
  have hcard : ((range W).filter Even).card = W / 2 := by
    rw [← card_range (W / 2)]
    symm
    obtain ⟨k, hk⟩ := (show Even W from heven)
    refine card_bij (fun n _ => 2 * n) ?_ ?_ ?_
    · intro n hn
      have hn' := mem_range.mp hn
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨n, by omega⟩⟩
    · intro n _ m _ heq
      omega
    · intro n hn
      obtain ⟨hnW, m, hm⟩ := mem_filter.mp hn
      have hn' := mem_range.mp hnW
      exact ⟨m, mem_range.mpr (by omega), by omega⟩
  have hsum : (∑ a ∈ range W, (F a / (W : ℝ)) * (F a)⁻¹) = 1 / 2 := calc
    _ = ∑ a ∈ range W, if Even a then (1 / (W : ℝ)) else 0 := by
      apply sum_congr rfl
      intro a _
      split_ifs with ha
      · have hFa : F a ≠ 0 := (hF a ha).ne'
        field_simp [hpos.ne', hFa]
      · simp [F, primorialApprox_eq_zero_of_odd hw (Nat.not_even_iff_odd.mp ha)]
    _ = (1 / (W : ℝ)) * (((range W).filter Even).card : ℝ) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ = _ := by rw [hcard, hdiv]; field_simp [hpos.ne']
  change Tendsto _ atTop (𝓝 (∑ a ∈ range W, F a / (W : ℝ) * (F a)⁻¹)) at hlimit
  rw [hsum] at hlimit
  simpa only [div_eq_mul_inv, F] using hlimit

private theorem tendsto_evenBlock_card_div_length {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun X : ℝ => ((evenBlock X (X ^ θ)).card : ℝ) / X ^ θ) atTop (𝓝 (1 / 2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hd : Tendsto (fun X : ℝ => (4 : ℝ) / X ^ θ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hθ)
  filter_upwards [hd.eventually (Iio_mem_nhds hε), eventually_gt_atTop (0 : ℝ)] with X hbound hX
  let Y := X ^ θ
  have hY : 0 < Y := Real.rpow_pos_of_pos hX _
  have hn := sum_evenBlock_periodic (W := 2) (by decide) (by decide) (fun _ => (1 : ℝ))
    (by simp) (by simp) X Y hX.le hY.le
  have htwo : ((range 2).filter Even) = {0} := by decide
  have hsup : (range 2).sup' ⟨0, by decide⟩ (fun _ => (1 : ℝ)) = 1 := sup'_const _ _
  dsimp only at hn
  rw [hsup] at hn
  have he : |((evenBlock X Y).card : ℝ) - Y / 2| ≤ 4 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num]
    simpa [htwo, nsmul_eq_mul] using hn
  change dist (((evenBlock X Y).card : ℝ) / Y) (1 / 2) < ε
  rw [Real.dist_eq, show ((evenBlock X Y).card : ℝ) / Y - (1 / 2 : ℝ) =
    (((evenBlock X Y).card : ℝ) - Y / 2) / Y by field_simp [hY.ne'], abs_div, abs_of_pos hY]
  exact (div_le_div_of_nonneg_right he hY.le).trans_lt hbound

/-- The lower represented-fraction conclusion at every nonnegative threshold
that is little-o of the normalized representation scale. The input square
moment and the fixed-class inputs concern the weight and the count themselves. -/
theorem normalizedSmallGoldbach_liminf_threshold_ge_of_projection
    {θ c : ℝ} (hθ : 0 < θ) (hc : 0 < c) (h : ℝ → ℕ) (ν : ℝ → ℕ → ℝ) (t : ℝ → ℝ)
    (hmajorant : PrescribedBlockPrimeMajorant θ c h ν)
    (hgInv : ∀ w : ℕ, 3 ≤ w → (∀ n : ℕ, Even n → 0 < primorialApprox w n) →
      Tendsto (fun X : ℝ => (1 / X ^ θ) * ∑ N ∈ evenBlock X (X ^ θ),
        normalizedSmallGoldbachCount X (h X) N / primorialApprox w N)
        atTop (𝓝 (1 / 2)))
    (hUClass : PrescribedBlockClassMeans θ (fun X => meanShiftedWeight (ν X) (h X)))
    (hUSecond : Tendsto (fun X : ℝ => blockL2Sq X (X ^ θ) (meanShiftedWeight (ν X) (h X)))
      atTop (𝓝 goldbachConst))
    (ht : ∀ᶠ X : ℝ in atTop, 0 ≤ t X)
    (htSmall : Tendsto (fun X : ℝ => t X /
      (((oddPrimesUpTo (h X)).card : ℝ) / Real.log X)) atTop (𝓝 0)) :
    c ≤ liminf (fun X : ℝ =>
      let E := evenBlock X (X ^ θ)
      ((E.filter (fun N => t X < (smallGoldbachCount (h X) N : ℝ))).card : ℝ) / (E.card : ℝ))
      atTop := by
  let g := fun X => normalizedSmallGoldbachCount X (h X)
  let U := fun X => meanShiftedWeight (ν X) (h X)
  let E := fun X : ℝ => evenBlock X (X ^ θ)
  let e := fun X : ℝ => ((E X).card : ℝ) / X ^ θ
  let r := fun X => ((Real.log X / ((oddPrimesUpTo (h X)).card : ℝ)) * t X)
  let R := fun X : ℝ =>
    (((E X).filter (fun N => t X < (smallGoldbachCount (h X) N : ℝ))).card : ℝ) / ((E X).card : ℝ)
  let b := twinPrimeConst
  have hb : 0 < b := twinPrimeConst_pos
  have he : Tendsto e atTop (𝓝 (1 / 2)) := tendsto_evenBlock_card_div_length hθ
  have hepos := (tendsto_order.1 he).1 0 (by norm_num)
  have htendsto : Tendsto r atTop (𝓝 0) := by
    convert htSmall using 1
    ext X
    dsimp only [r]
    rw [div_div_eq_mul_div, mul_comm (t X), div_mul_eq_mul_div]
  have hRupper : ∀ᶠ X : ℝ in atTop, R X ≤ 1 := by
    filter_upwards [hepos, eventually_ge_atTop (1 : ℝ)] with X heX hX
    have hEpos : 0 < ((E X).card : ℝ) := by
      have hY : 0 < X ^ θ := Real.rpow_pos_of_pos (by linarith) _
      simpa only [zero_mul] using (lt_div_iff₀ hY).mp heX
    exact (div_le_one hEpos).2 (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
  change c ≤ liminf R atTop
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hgap := (tendsto_const_nhds (x := goldbachConst)).sub tendsto_goldbachPartial
  rw [sub_self] at hgap
  have hgap' := hgap.const_mul 2
  rw [mul_zero] at hgap'
  obtain ⟨w, ⟨hw, hF⟩, hwGap⟩ := (eventually_primorialApprox_lower.and
    (hgap'.eventually (Iio_mem_nhds (sq_pos_of_pos (mul_pos hε hb))))).exists
  let F := primorialApprox w
  let M := fun X : ℝ => (1 / X ^ θ) * ∑ N ∈ E X, g X N / F N
  let D := fun X : ℝ => blockL2Sq X (X ^ θ) (fun N => U X N - F N)
  let L := fun X : ℝ => c * (M X / e X - r X / b) - Real.sqrt (D X / e X) / b
  have hM : Tendsto M atTop (𝓝 (1 / 2)) :=
    hgInv w hw (fun n hn => hb.trans_le (hF n hn))
  have hD : Tendsto D atTop (𝓝 (goldbachConst - goldbachPartial w)) :=
    tendsto_blockL2Sq_sub_primorialApprox_of_classMeans hθ hUClass hUSecond hw
  have hML := (hM.div he (by norm_num)).sub (htendsto.div_const b)
  norm_num at hML
  have hDL := (Real.continuous_sqrt.continuousAt.tendsto.comp (hD.div he (by norm_num))).div_const b
  rw [show (goldbachConst - goldbachPartial w) / (1 / 2 : ℝ) =
    2 * (goldbachConst - goldbachPartial w) by ring] at hDL
  have hL := (hML.const_mul c).sub hDL
  rw [mul_one] at hL
  have hsmall : Real.sqrt (2 * (goldbachConst - goldbachPartial w)) / b < ε := by
    apply (div_lt_iff₀ hb).2
    exact ((Real.sqrt_lt_sqrt_iff_of_pos (sq_pos_of_pos (mul_pos hε hb))).2 hwGap).trans_eq
      (Real.sqrt_sq (mul_nonneg hε.le hb.le))
  have hLlower := (tendsto_order.1 hL).1 (c - ε) (by linarith)
  have hpoint : ∀ᶠ X : ℝ in atTop, L X ≤ R X := by
    filter_upwards [hmajorant, ht, hepos, eventually_ge_atTop (1 : ℝ)] with X hm htX heX hX
    obtain ⟨hh, hhX, hν, hprime⟩ := hm
    let Y := X ^ θ
    let A : ℝ := (E X).card
    let S := ∑ N ∈ E X, (U X N - F N)^2
    have hY : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
    have hA : 0 < A := by
      change 0 < A / Y at heX
      simpa only [zero_mul] using (lt_div_iff₀ hY).mp heX
    have hS : 0 ≤ S := sum_nonneg (fun _ _ => sq_nonneg _)
    have hM' : M X / e X = (∑ N ∈ E X, g X N / F N) / A := by
      change (1 / Y) * (∑ N ∈ E X, g X N / F N) / (A / Y) = _
      field_simp [hY.ne', hA.ne']
    have hD' : D X / e X = S / A := by
      change (1 / Y) * S / (A / Y) = _
      field_simp [hY.ne', hA.ne']
    have hDsq : Real.sqrt (S / A) = Real.sqrt (A * S) / A := by
      rw [Real.sqrt_div hS, Real.sqrt_mul hA.le]
      calc
        _ = (Real.sqrt A * Real.sqrt S) / (Real.sqrt A)^2 := by
          field_simp [(Real.sqrt_pos.mpr hA).ne']
        _ = _ := by rw [Real.sq_sqrt hA.le]
    have hfin := normalizedSmallGoldbach_threshold_le_shiftedWeight X Y c b (t X) (h X)
      (ν X) F hX hc hb htX hh hhX hν hprime
      (fun N hN => hF N (mem_filter.mp hN).2)
    change c * ((∑ N ∈ E X, g X N / F N) - A * (r X / b)) ≤
      ((((E X).filter (fun N => t X < (smallGoldbachCount (h X) N : ℝ))).card : ℝ)) +
        Real.sqrt (A * S) / b at hfin
    have hfin' := div_le_div_of_nonneg_right hfin hA.le
    change c * (M X / e X - r X / b) - Real.sqrt (D X / e X) / b ≤ R X
    rw [hM', hD', hDsq]
    have hleft : c * ((∑ N ∈ E X, g X N / F N) - A * (r X / b)) / A =
        c * ((∑ N ∈ E X, g X N / F N) / A - r X / b) := by field_simp [hA.ne']
    rw [hleft, add_div] at hfin'
    rw [div_right_comm (Real.sqrt (A * S)) b A] at hfin'
    exact sub_le_iff_le_add.mpr hfin'
  have hRlower : ∀ᶠ X : ℝ in atTop, c - ε ≤ R X := by
    filter_upwards [hpoint, hLlower] with X hp hl
    exact hl.le.trans hp
  have hco := isCoboundedUnder_ge_of_eventually_le atTop hRupper
  linarith [le_liminf_of_le hco hRlower]

theorem normalizedSmallGoldbach_liminf_threshold_ge
    {θ c : ℝ} (hθ : 0 < θ) (hc : 0 < c) (h : ℝ → ℕ) (ν : ℝ → ℕ → ℝ) (t : ℝ → ℝ)
    (hmajorant : PrescribedBlockPrimeMajorant θ c h ν)
    (hgClass : PrescribedBlockClassMeans θ (fun X => normalizedSmallGoldbachCount X (h X)))
    (hUClass : PrescribedBlockClassMeans θ (fun X => meanShiftedWeight (ν X) (h X)))
    (hUSecond : Tendsto (fun X : ℝ => blockL2Sq X (X ^ θ) (meanShiftedWeight (ν X) (h X)))
      atTop (𝓝 goldbachConst))
    (ht : ∀ᶠ X : ℝ in atTop, 0 ≤ t X)
    (htSmall : Tendsto (fun X : ℝ => t X /
      (((oddPrimesUpTo (h X)).card : ℝ) / Real.log X)) atTop (𝓝 0)) :
    c ≤ liminf (fun X : ℝ =>
      let E := evenBlock X (X ^ θ)
      ((E.filter (fun N => t X < (smallGoldbachCount (h X) N : ℝ))).card : ℝ) / (E.card : ℝ))
      atTop :=
  normalizedSmallGoldbach_liminf_threshold_ge_of_projection hθ hc h ν t hmajorant
    (fun _ hw hF => tendsto_inverse_primorial_mean hgClass hw hF) hUClass hUSecond ht htSmall

end Goldbach
