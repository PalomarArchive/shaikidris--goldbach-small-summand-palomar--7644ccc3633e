module
public import Goldbach.PairCutoffScale
public import Goldbach.PairPositiveProportion
@[expose] public section

/-!
# Represented fractions at critical and subcritical cutoffs
-/

namespace Goldbach

open Filter Finset
open scoped Topology

/-- For every fixed positive critical multiplier, the represented even fraction
is eventually bounded below under the stated half-block prime supply. -/
theorem criticalCutoff_representedFraction_pos_of_halfBlockPrimeSupply
    (c a : ℝ) (hc : 0 < c) (ha : 0 < a)
    (halfBlockPrimeSupply : ∀ᶠ X : ℝ in atTop,
      let Y := X ^ (3 / 4 : ℝ)
      a * (Y / Real.log X) ≤ ((PrimeShifts.primesInBlock X (Y / 2)).card : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℝ in atTop,
      let Y := X ^ (3 / 4 : ℝ)
      let h := ⌊c * Real.log X * Real.log (Real.log X)⌋₊
      δ ≤ (((evenBlock X Y).filter (fun N => 0 < smallGoldbachCount h N)).card : ℝ) /
        ((evenBlock X Y).card : ℝ) := by
  obtain ⟨H, δ, _, hδ, hfraction⟩ := eventually_representedFraction_pos_of_halfBlockPrimeSupply
    a (c / 2) ha (by positivity) halfBlockPrimeSupply
  have hmean := (tendsto_oddPrimeCount_criticalCutoff c hc).comp Real.tendsto_log_atTop
  have hlower := (tendsto_order.1 hmean).1 (c / 2) (by linarith)
  have hrange := Real.tendsto_log_atTop.eventually (eventually_criticalCutoff_in_pair_range c H hc)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hfraction, hrange, hlower] with X hf hRange hμ
  exact hf _ hRange.1 hRange.2 hμ.le

private theorem card_represented_le_sum_sq_of_cutoff_le (X Y : ℝ) {h k : ℕ} (hk : h ≤ k) :
    (((evenBlock X Y).filter (fun N => 0 < smallGoldbachCount h N)).card : ℝ) ≤
      ∑ N ∈ evenBlock X Y, (smallGoldbachCount k N : ℝ)^2 := by
  let hits := (evenBlock X Y).filter (fun N => 0 < smallGoldbachCount h N)
  have hcounts (N : ℕ) : smallGoldbachCount h N ≤ smallGoldbachCount k N := by
    unfold smallGoldbachCount oddPrimesUpTo
    apply card_le_card
    exact filter_subset_filter _ (filter_subset_filter _ (Icc_subset_Icc_right hk))
  change (hits.card : ℝ) ≤ _
  calc
    _ = ∑ _ ∈ hits, (1 : ℝ) := by simp
    _ ≤ ∑ N ∈ hits, (smallGoldbachCount k N : ℝ)^2 := by
      apply sum_le_sum
      intro N hN
      have hpos := (mem_filter.mp hN).2
      have hone : (1 : ℝ) ≤ (smallGoldbachCount k N : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hpos).trans (hcounts N)
      nlinarith [mul_nonneg (sub_nonneg.mpr hone) (by positivity : (0 : ℝ) ≤ smallGoldbachCount k N)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun N _ _ => sq_nonneg _)

/-- At any subcritical cutoff the represented even fraction tends to zero.
The proof pads bounded cutoffs to the lower threshold of the pair moment. -/
theorem subcriticalCutoff_representedFraction_tendsto_zero (h : ℝ → ℕ)
    (subcritical : Tendsto (fun X : ℝ => (h X : ℝ) / (Real.log X * Real.log (Real.log X)))
      atTop (𝓝 0)) :
    Tendsto (fun X : ℝ =>
      let Y := X ^ (3 / 4 : ℝ)
      (((evenBlock X Y).filter (fun N => 0 < smallGoldbachCount (h X) N)).card : ℝ) /
        ((evenBlock X Y).card : ℝ)) atTop (𝓝 0) := by
  obtain ⟨H, C, _, hC, hmoment⟩ := evenBlock_secondMoment_le
  let k := fun X => max (h X) ⌈H⌉₊
  have hloglog := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hdenom : Tendsto (fun X : ℝ => Real.log X * Real.log (Real.log X)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ Real.tendsto_log_atTop
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 0, hloglog.eventually_ge_atTop 1]
      with X hlog hloglog'
    exact le_mul_of_one_le_right hlog hloglog'
  have hkcutoff : Tendsto (fun X => (k X : ℝ) / (Real.log X * Real.log (Real.log X)))
      atTop (𝓝 0) := by
    have hfixed : Tendsto (fun X => (⌈H⌉₊ : ℝ) / (Real.log X * Real.log (Real.log X)))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop hdenom
    have htotal := subcritical.add hfixed
    simp only [add_zero] at htotal
    apply squeeze_zero' ?_ ?_ htotal
    · filter_upwards [hdenom.eventually_ge_atTop 0] with X hden
      exact div_nonneg (Nat.cast_nonneg _) hden
    · filter_upwards [hdenom.eventually_ge_atTop 0] with X hden
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hden
      have hkNat : k X ≤ h X + ⌈H⌉₊ := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      exact_mod_cast hkNat
  have hμ := tendsto_oddPrimeCount_subcriticalCutoff k hkcutoff
  have hbound := (hμ.add (hμ.pow 2)).const_mul C
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, mul_zero] at hbound
  apply squeeze_zero' ?_ ?_ hbound
  · exact Eventually.of_forall fun X => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hbelow := hkcutoff.eventually (Iio_mem_nhds (zero_lt_one : 0 < (1 : ℝ)))
  have hrange := Real.tendsto_log_atTop.eventually (eventually_criticalCutoff_in_pair_range 1 H one_pos)
  filter_upwards [hmoment, hbelow, hrange, Real.tendsto_log_atTop.eventually_gt_atTop 1]
    with X hM hkbelow hRange hL
  let Y := X ^ (3 / 4 : ℝ)
  have hdenomPos : 0 < Real.log X * Real.log (Real.log X) :=
    mul_pos (by linarith) (Real.log_pos hL)
  have hkfloor : k X ≤ ⌊1 * Real.log X * Real.log (Real.log X)⌋₊ := by
    apply Nat.le_floor
    simpa only [one_mul] using ((div_lt_iff₀ hdenomPos).mp hkbelow).le
  have hkUpper : (k X : ℝ) ≤ Real.log X ^ 2 := (Nat.cast_le.mpr hkfloor).trans hRange.2
  have hkLower : H ≤ (k X : ℝ) :=
    (Nat.le_ceil H).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hsum := card_represented_le_sum_sq_of_cutoff_le X Y (le_max_left (h X) ⌈H⌉₊)
  exact (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)).trans (hM (k X) hkLower hkUpper)

end Goldbach
