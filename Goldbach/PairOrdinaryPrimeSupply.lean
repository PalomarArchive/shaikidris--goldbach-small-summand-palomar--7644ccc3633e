module
public import Goldbach.PairCriticalFractions
public import Goldbach.PairCountProjections
@[expose] public section

/-! # Critical Goldbach fractions from ordinary full-block prime supply -/

namespace Goldbach

open Finset Filter
open scoped Topology

/-- The last `h` integers of a real-endpoint block contribute at most
`h` primes to its prime count. -/
theorem primesInBlock_card_le_interior_add (X Y : ℝ) (h : ℕ)
    (hX : 0 ≤ X) (hh : (h : ℝ) ≤ Y) :
    (PrimeShifts.primesInBlock X Y).card ≤
      (PrimeShifts.primesInBlock X (Y - h)).card + h := by
  let P := PrimeShifts.primesInBlock X Y
  let I := PrimeShifts.primesInBlock X (Y - h)
  let U := ⌊X + (Y - (h : ℝ))⌋₊
  have hU : U + h = ⌊X + Y⌋₊ := by
    rw [← Nat.floor_add_natCast (by linarith : 0 ≤ X + (Y - (h : ℝ)))]
    congr 1
    ring
  have hsub : I ⊆ P := by
    intro q hq
    obtain ⟨hr, hp⟩ := mem_filter.mp hq
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hr
    change q ≤ U at hu
    have hqhi : q ≤ ⌊X + Y⌋₊ := by rw [← hU]; omega
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl, hqhi⟩, hp⟩
  have hend : P \ I ⊆ Ioc U (U + h) := by
    intro q hq
    obtain ⟨hqP, hqI⟩ := mem_sdiff.mp hq
    obtain ⟨hr, hp⟩ := mem_filter.mp hqP
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hr
    refine mem_Ioc.mpr ⟨?_, by simpa only [hU] using hu⟩
    exact lt_of_not_ge fun hqU => hqI (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl, hqU⟩, hp⟩)
  have hc : (P \ I).card ≤ h :=
    (card_le_card hend).trans_eq (by rw [Nat.card_Ioc, Nat.add_sub_cancel_left])
  have he := card_sdiff_add_card_inter P I
  rw [inter_eq_right.mpr hsub] at he
  change P.card ≤ I.card + h
  omega

/-- The ordinary PNT normalization yields the lower block prime supply. -/
theorem shortIntervalPrimeSupply_of_blockPrimeCountMean {θ : ℝ}
    (hmean : BlockPrimeCountMean θ) : PrimeShifts.ShortIntervalPrimeSupply θ := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  have h := (tendsto_order.1 hmean).1 (1 / 2) (by norm_num)
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with X ha hX
  let Y := X ^ θ
  have hY : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
  have hL : 0 < Real.log X := Real.log_pos hX
  have ha' : (1 / 2 : ℝ) < Real.log X / Y * ((PrimeShifts.primesInBlock X Y).card : ℝ) := ha
  change (1 / 2 : ℝ) * (Y / Real.log X) ≤ ((PrimeShifts.primesInBlock X Y).card : ℝ)
  calc
    _ ≤ (Real.log X / Y * ((PrimeShifts.primesInBlock X Y).card : ℝ)) * (Y / Real.log X) :=
      mul_le_mul_of_nonneg_right ha'.le (div_nonneg hY.le hL.le)
    _ = _ := by field_simp

private theorem eventually_interiorPrimeSupply_of_full
    (a : ℝ) (ha : 0 < a)
    (hs : ∀ᶠ X : ℝ in atTop,
      let Y := X ^ (3 / 4 : ℝ)
      a * (Y / Real.log X) ≤ ((PrimeShifts.primesInBlock X Y).card : ℝ)) :
    ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, (h : ℝ) ≤ (Real.log X)^2 →
      let Y := X ^ (3 / 4 : ℝ)
      (h : ℝ) ≤ Y ∧ (a / 2) * (Y / Real.log X) ≤
        ((PrimeShifts.primesInBlock X (Y - (h : ℝ))).card : ℝ) := by
  have ht : Tendsto (fun X : ℝ => Real.log X ^ 3 / X ^ (3 / 4 : ℝ)) atTop (𝓝 0) := by
    refine (isLittleO_log_rpow_rpow_atTop (s := 3/4) (3 : ℝ)
      (by norm_num)).tendsto_div_nhds_zero.congr fun X => ?_
    exact congrArg (fun v : ℝ => v / X ^ (3 / 4 : ℝ)) (Real.rpow_natCast _ 3)
  have hscale := (isLittleO_log_rpow_rpow_atTop (s := 3/4) (2 : ℝ) (by norm_num)).tendsto_div_nhds_zero
  filter_upwards [hs, ht.eventually (Iio_mem_nhds (show 0 < a / 2 by positivity)),
    hscale.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)), eventually_gt_atTop (1 : ℝ)]
    with X hp htail hshort hX h hc
  let Y := X ^ (3 / 4 : ℝ)
  have hXpos : 0 < X := by linarith
  have hY : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hL : 0 < Real.log X := Real.log_pos hX
  have hhY : (h : ℝ) ≤ Y := by
    apply hc.trans
    have hpow : Real.log X ^ (2 : ℝ) = Real.log X ^ (2 : ℕ) := Real.rpow_natCast _ 2
    rw [hpow] at hshort
    simpa only [one_mul] using ((div_lt_iff₀ hY).mp hshort).le
  have hthin : (h : ℝ) ≤ (a / 2) * (Y / Real.log X) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hL).mpr
    have hmul := mul_le_mul_of_nonneg_right hc hL.le
    have htail' := (div_lt_iff₀ hY).mp htail
    nlinarith [hmul, htail']
  have hcount : ((PrimeShifts.primesInBlock X Y).card : ℝ) ≤
      ((PrimeShifts.primesInBlock X (Y - (h : ℝ))).card : ℝ) + h := by
    exact_mod_cast primesInBlock_card_le_interior_add X Y h hXpos.le hhY
  have hsupply : a * (Y / Real.log X) ≤ ((PrimeShifts.primesInBlock X Y).card : ℝ) := hp
  exact ⟨hhY, by linarith⟩

/-- Full-block lower prime supply yields a positive represented
fraction at each fixed critical multiplier. -/
theorem criticalCutoff_representedFraction_pos_of_shortIntervalPrimeSupply
    (c : ℝ) (hc : 0 < c) (hs : PrimeShifts.ShortIntervalPrimeSupply (3 / 4)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℝ in atTop,
      let Y := X ^ (3 / 4 : ℝ)
      let h := ⌊c * Real.log X * Real.log (Real.log X)⌋₊
      δ ≤ (((evenBlock X Y).filter (fun N => 0 < smallGoldbachCount h N)).card : ℝ) /
        ((evenBlock X Y).card : ℝ) := by
  obtain ⟨a, ha, haSupply⟩ := hs
  obtain ⟨H, C, hH, hC, hmoment⟩ := evenBlock_secondMoment_le
  let m := c / 2
  have hm : 0 < m := by positivity
  let b := a / 4
  have hb : 0 < b := by positivity
  have hmean := (tendsto_oddPrimeCount_criticalCutoff c hc).comp Real.tendsto_log_atTop
  have hlower := (tendsto_order.1 hmean).1 (c / 2) (by linarith)
  have hrange := Real.tendsto_log_atTop.eventually (eventually_criticalCutoff_in_pair_range c H hc)
  have hSupply := eventually_interiorPrimeSupply_of_full a ha haSupply
  have hlarge := (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 4 by norm_num)).eventually_ge_atTop 4
  refine ⟨(b^2 * m) / (C * (1 + m)), by positivity, ?_⟩
  filter_upwards [hSupply, hmoment, hrange, hlower, hlarge, eventually_ge_atTop (2 : ℝ)]
    with X hI hQ hR hμ hY4 hX
  let Y := X ^ (3 / 4 : ℝ)
  let h := ⌊c * Real.log X * Real.log (Real.log X)⌋₊
  let μ := ((oddPrimesUpTo h).card : ℝ) / Real.log X
  obtain ⟨hhY, hIL⟩ := hI h hR.2
  have hX0 : 0 ≤ X := by linarith
  have hY0 : 0 ≤ Y := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hYleX : Y ≤ X := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (show 1 ≤ X by linarith) (show (3 / 4 : ℝ) ≤ 1 by norm_num)
  have hblock : ((evenBlock X Y).card : ℝ) ≤ 2 * Y := by
    have hs : (evenBlock X Y).card ≤ (intBlock X Y).card := card_le_card (filter_subset _ _)
    have hh : ((evenBlock X Y).card : ℝ) ≤ (PrimeShifts.naturalBlockLength X Y : ℝ) := by
      exact Nat.cast_le.mpr (by simpa only [intBlock, Nat.card_Ioc, PrimeShifts.naturalBlockLength] using hs)
    linarith [(PrimeShifts.naturalBlockLength_bounds X Y hX0 hY0).2]
  have hEven : 0 < (evenBlock X Y).card := by
    have hfloor : ⌊X⌋₊ + 2 ≤ ⌊X + Y⌋₊ := by
      apply Nat.le_floor
      push_cast
      linarith [Nat.floor_le hX0]
    apply card_pos.mpr
    refine ⟨2 * (⌊X⌋₊ / 2 + 1), mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩⟩
    exact ⟨⌊X⌋₊ / 2 + 1, by omega⟩
  have hInterior : b * (((evenBlock X Y).card : ℝ) / Real.log X) ≤
      ((PrimeShifts.primesInBlock X (Y - h)).card : ℝ) := calc
    _ ≤ b * ((2 * Y) / Real.log X) := by gcongr
    _ = (a / 2) * (Y / Real.log X) := by dsimp only [b]; ring
    _ ≤ _ := hIL
  have hμm : m ≤ μ := hμ.le
  have hμpos : 0 < μ := hm.trans_le hμm
  have hfrac := representedFraction_ge_of_interiorPrimeSupply X Y h hX (hhY.trans hYleX) hhY
    hEven b C hb hC hInterior hμpos (hQ h hR.1 hR.2)
  have hratio : m / (1 + m) ≤ μ / (1 + μ) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).2 (by nlinarith)
  calc
    _ = (b^2 / C) * (m / (1 + m)) := by field_simp
    _ ≤ (b^2 / C) * (μ / (1 + μ)) := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = (b^2 * μ) / (C * (1 + μ)) := by field_simp
    _ ≤ _ := hfrac

/-- Both critical fractions on the three-quarter block using full-block
lower prime supply. -/
theorem criticalCutoff_twoFractions_of_shortIntervalPrimeSupply
    (c : ℝ) (hc : 0 < c) (hs : PrimeShifts.ShortIntervalPrimeSupply (3 / 4)) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ ∀ᶠ X : ℝ in atTop,
      let Y := X ^ (3 / 4 : ℝ)
      let h := ⌊c * Real.log X * Real.log (Real.log X)⌋₊
      δ ≤ (((evenBlock X Y).filter (fun N => 0 < smallGoldbachCount h N)).card : ℝ) /
        ((evenBlock X Y).card : ℝ) ∧
      ε ≤ (exceptionalEvenCount X Y h : ℝ) / ((evenBlock X Y).card : ℝ) := by
  obtain ⟨δ, hδ, hrepresented⟩ := criticalCutoff_representedFraction_pos_of_shortIntervalPrimeSupply c hc hs
  obtain ⟨ε, hε, hmissed⟩ := GoldbachEvenClasses.repository_critical_cutoff_positive_miss
    (3 / 4) c (by norm_num) (by norm_num) hc
  refine ⟨δ, ε, hδ, hε, ?_⟩
  filter_upwards [hrepresented, hmissed, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hhit hmiss hX hlogX
  have hy : X ^ (3 / 4 : ℝ) ≤ X := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX (show (3 / 4 : ℝ) ≤ 1 by norm_num)
  have hcutoff : (⌊c * Real.log X * Real.log (Real.log X)⌋₊ : ℝ) ≤
      c * Real.log X * Real.log (Real.log X) :=
    Nat.floor_le (mul_nonneg (mul_nonneg hc.le (by linarith)) (Real.log_nonneg hlogX))
  exact ⟨hhit, hmiss _ le_rfl hy _ hcutoff⟩

#print axioms primesInBlock_card_le_interior_add
#print axioms shortIntervalPrimeSupply_of_blockPrimeCountMean
#print axioms criticalCutoff_representedFraction_pos_of_shortIntervalPrimeSupply
#print axioms criticalCutoff_twoFractions_of_shortIntervalPrimeSupply

end Goldbach
