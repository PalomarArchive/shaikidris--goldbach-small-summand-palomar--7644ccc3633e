module
public import PNTPrimorialRatio
public import PNTDyadic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import PrimeShifts.IntervalResidueBuckets
@[expose] public section

/-!
# The constructive half of the density-one shift-budget theorem

Use positive multiples of a primorial at the clipped radius. Partition the
missed primes by residue and by intervals of width equal to the shift span.
Each resulting class contains at most one missed prime. Mertens' estimate
and the growing budget make the resulting missed fraction tend to zero.
-/

namespace PrimeShifts

open Filter Finset Real Asymptotics

/-- The first `m` positive multiples of `w`, viewed as signed shifts. -/
def densityProgression (w m : ℕ) : Finset ℤ :=
  (Icc 1 m).image (fun j : ℕ => (j : ℤ) * (w : ℤ))

theorem densityProgression_card_le (w m : ℕ) :
    (densityProgression w m).card ≤ m := by
  exact card_image_le.trans (by simp)

/-- Two missed primes cannot occupy the same residue class and the same
integer interval of width `m * w`. -/
theorem densityProgression_missed_card_le
    (X Y : ℝ) (w m : ℕ) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hw : 0 < w) (hm : 0 < m) (hwX : (w : ℝ) ≤ X) :
    (((primesInBlock X Y) \ coveredPrimesInBlock X Y (densityProgression w m)).card : ℝ)
      ≤ (w.totient : ℝ) * ((Y + 1) / ((m : ℝ) * w) + 2) := by
  classical
  let P := primesInBlock X Y
  let A := P \ coveredPrimesInBlock X Y (densityProgression w m)
  let a : ℤ := (⌊X⌋₊ : ℕ)
  let b : ℤ := (⌊X + Y⌋₊ : ℕ)
  let d : ℤ := (m : ℤ) * (w : ℤ)
  let R := (A.image (fun p : ℕ => (p : ℤ))).image (fun p => p % (w : ℤ))
  have hwz : (0 : ℤ) < w := by exact_mod_cast hw
  have hd : 0 < d := by dsimp [d]; positivity
  have hab : a ≤ b := by
    dsimp [a, b]
    exact_mod_cast Nat.floor_le_floor (show X ≤ X + Y by linarith)
  have hA (p : ℕ) (hp : p ∈ A) : p ∈ P := (mem_sdiff.mp hp).1
  have hbounds (p : ℕ) (hp : p ∈ A) : a ≤ (p : ℤ) ∧ (p : ℤ) ≤ b := by
    have hi := mem_Ioc.mp (mem_filter.mp (hA p hp)).1
    dsimp [a, b]
    exact ⟨by exact_mod_cast hi.1.le, by exact_mod_cast hi.2⟩
  have hR : R.card ≤ w.totient := by
    apply prime_occupied_residue_card_le _ w hw
    · intro p hp
      exact (mem_filter.mp (hA p hp)).2
    · intro p hp
      have hpX := (mem_Ioc.mp (mem_filter.mp (hA p hp)).1).1
      have hh : w ≤ ⌊X⌋₊ := Nat.le_floor hwX
      exact hh.trans_lt hpX
  let key := fun p : ℕ => ((p : ℤ) / d, (p : ℤ) % (w : ℤ))
  have hmaps : ∀ p ∈ A, key p ∈ (Icc (a / d) (b / d)) ×ˢ R := by
    intro p hp
    apply mem_product.mpr
    exact ⟨mem_Icc.mpr ⟨Int.ediv_le_ediv hd (hbounds p hp).1,
      Int.ediv_le_ediv hd (hbounds p hp).2⟩, mem_image_of_mem _ (mem_image_of_mem _ hp)⟩
  have ordered (p q : ℕ) (hp : p ∈ A) (hq : q ∈ A)
      (heq : key p = key q) (horder : p ≤ q) : p = q := by
    have hwin : (p : ℤ) / d = (q : ℤ) / d := congrArg Prod.fst heq
    have hres : (p : ℤ) % (w : ℤ) = (q : ℤ) % (w : ℤ) := congrArg Prod.snd heq
    by_contra hne
    have hdiff_pos : 0 < (q : ℤ) - (p : ℤ) := by omega
    have hdiff_lt : (q : ℤ) - (p : ℤ) < d := by
      have hpdiv := Int.ediv_mul_add_emod (p : ℤ) d
      have hqdiv := Int.ediv_mul_add_emod (q : ℤ) d
      have hqrem := Int.emod_lt_of_pos (q : ℤ) hd
      have hprem := Int.emod_nonneg (p : ℤ) (ne_of_gt hd)
      rw [hwin] at hpdiv
      omega
    let j : ℤ := (q : ℤ) / (w : ℤ) - (p : ℤ) / (w : ℤ)
    have hdiff : (q : ℤ) - (p : ℤ) = j * (w : ℤ) := by
      dsimp [j]
      rw [sub_mul]
      have hpdiv := Int.ediv_mul_add_emod (p : ℤ) (w : ℤ)
      have hqdiv := Int.ediv_mul_add_emod (q : ℤ) (w : ℤ)
      omega
    have hj : 0 < j := by
      rw [hdiff] at hdiff_pos
      by_contra! hn
      exact (not_lt_of_ge (Int.mul_nonpos_of_nonpos_of_nonneg hn hwz.le)) hdiff_pos
    have hjm : j ≤ m := by
      rw [hdiff] at hdiff_lt
      dsimp [d] at hdiff_lt
      by_contra! hn
      exact (not_lt_of_ge (Int.mul_le_mul_of_nonneg_right hn.le hwz.le)) hdiff_lt
    have hjcast : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj.le
    have hshift : j * (w : ℤ) ∈ densityProgression w m := by
      apply mem_image.mpr
      refine ⟨j.toNat, mem_Icc.mpr ⟨?_, ?_⟩, by rw [hjcast]⟩
      · omega
      · omega
    have hpcover : p ∈ coveredPrimesInBlock X Y (densityProgression w m) := by
      exact mem_filter.mpr ⟨hA p hp, _, hshift, q, hA q hq, by omega⟩
    exact (mem_sdiff.mp hp).2 hpcover
  have hinj : Set.InjOn key (↑A : Set ℕ) := by
    intro p hp q hq heq
    rcases le_total p q with h | h
    · exact ordered p q hp hq heq h
    · exact (ordered q p hq hp heq.symm h).symm
  have hcount := Finset.card_le_card_of_injOn key hmaps hinj
  rw [card_product, Int.card_Icc] at hcount
  rw [show b / d + 1 - a / d = b / d - a / d + 1 by omega] at hcount
  have hwindow : (0 : ℤ) ≤ b / d - a / d + 1 := by
    have := Int.ediv_le_ediv hd hab
    omega
  have hwinbound := interval_window_count_mul_le a b d hd
  have hfloor : ((b : ℤ) : ℝ) - ((a : ℤ) : ℝ) ≤ Y + 1 := by
    dsimp [a, b]
    push_cast
    linarith [Nat.floor_le (show 0 ≤ X + Y by positivity), Nat.lt_floor_add_one X]
  have hbcast : ((b / d - a / d + 1).toNat : ℝ)
      = ((b / d - a / d + 1 : ℤ) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hwindow
  have hdreal : (0 : ℝ) < (m : ℝ) * w := by positivity
  have hquot : ((b / d - a / d + 1).toNat : ℝ)
      ≤ (Y + 1) / ((m : ℝ) * w) + 2 := by
    rw [hbcast]
    have hu : ((b / d - a / d + 1 : ℤ) : ℝ) * (d : ℝ)
        ≤ (b : ℝ) - (a : ℝ) + 2 * (d : ℝ) := by exact_mod_cast hwinbound
    have hdc : (d : ℝ) = (m : ℝ) * w := by dsimp [d]; push_cast; rfl
    rw [hdc] at hu
    have hmul : ((b / d - a / d + 1 : ℤ) : ℝ) * ((m : ℝ) * w)
        ≤ (Y + 1) + 2 * ((m : ℝ) * w) := by linarith
    have hq := (le_div_iff₀ hdreal).2 hmul
    rwa [add_div, mul_div_cancel_right₀ _ hdreal.ne'] at hq
  calc
    (A.card : ℝ) ≤ ((b / d - a / d + 1).toNat : ℝ) * R.card := by exact_mod_cast hcount
    _ ≤ ((Y + 1) / ((m : ℝ) * w) + 2) * w.totient :=
      mul_le_mul hquot (by exact_mod_cast hR) (by positivity) (by positivity)
    _ = _ := mul_comm _ _

/-- Clipping the shift radius to the block loses at most a constant factor
on the double-logarithmic scale. -/
private theorem clippedRadiusScale (θ : ℝ) (hθ : 0 < θ) (D : ℝ → ℝ)
    (hcap : ∀ᶠ x : ℝ in atTop, D x ≤ x)
    (hD : Tendsto (fun x : ℝ => D x / log x) atTop atTop) :
    let U := fun x : ℝ => min (D x) (x ^ θ) / log x
    Tendsto U atTop atTop ∧
      (∀ᶠ x : ℝ in atTop, log (log (D x / log x)) / 2 ≤ log (log (U x))) := by
  dsimp
  have hsmall := (isLittleO_log_rpow_atTop (half_pos hθ)).tendsto_div_nhds_zero
  have hxpow : ∀ᶠ x : ℝ in atTop, x ^ (θ / 2) ≤ x ^ θ / log x := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hsmall.eventually (eventually_lt_nhds zero_lt_one)] with x hx hsmallx
    have hp : 0 < x ^ (θ / 2) := Real.rpow_pos_of_pos (by linarith) _
    have hl : 0 < log x := Real.log_pos hx
    have hle : log x ≤ x ^ (θ / 2) := by simpa only [one_mul] using ((div_lt_iff₀ hp).1 hsmallx).le
    apply (le_div_iff₀ hl).2
    calc
      x ^ (θ / 2) * log x ≤ x ^ (θ / 2) * x ^ (θ / 2) :=
        mul_le_mul_of_nonneg_left hle hp.le
      _ = x ^ θ := by rw [← Real.rpow_add (by linarith), add_halves]
  have hpowTop := tendsto_atTop_mono' atTop hxpow (tendsto_rpow_atTop (half_pos hθ))
  have hU : Tendsto (fun x : ℝ => min (D x) (x ^ θ) / log x) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [hD.eventually_ge_atTop b, hpowTop.eventually_ge_atTop b,
      eventually_gt_atTop (1 : ℝ)] with x hb hd hx
    rcases le_total (D x) (x ^ θ) with h | h
    · simpa [min_eq_left h] using hb
    · simpa [min_eq_right h] using hd
  refine ⟨hU, ?_⟩
  have hloglog := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hcap, hxpow, eventually_gt_atTop (Real.exp 1),
    hD.eventually_gt_atTop (Real.exp 1),
    hloglog.eventually_ge_atTop (max 0 (-2 * log (θ / 2)))] with x hxcap hp hx hDx hlog
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr zero_lt_one).trans hx
  have hL : 1 < log x := Real.lt_log_iff_exp_lt (by linarith : 0 < x) |>.2 hx
  have hdlog : 0 < log (D x / log x) :=
    Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans hDx)
  have hgle : log (log (D x / log x)) ≤ log (log x) := by
    apply Real.log_le_log hdlog
    apply Real.log_le_log (by linarith [Real.one_lt_exp_iff.mpr zero_lt_one])
    apply (div_le_iff₀ (by linarith : 0 < log x)).2
    exact hxcap.trans (by nlinarith)
  rcases le_total (D x) (x ^ θ) with h | h
  · rw [min_eq_left h]
    have : 0 ≤ log (log (D x / log x)) := by
      apply Real.log_nonneg
      exact (Real.lt_log_iff_exp_lt (by linarith [Real.one_lt_exp_iff.mpr zero_lt_one])).2 hDx |>.le
    linarith
  · rw [min_eq_right h]
    have hpLog : (θ / 2) * log x ≤ log (x ^ θ / log x) := by
      rw [← Real.log_rpow (by linarith : 0 < x)]
      exact Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hp
    have hlogLower := Real.log_le_log (mul_pos (half_pos hθ) (by linarith : 0 < log x)) hpLog
    rw [Real.log_mul (ne_of_gt (half_pos hθ)) (by linarith : log x ≠ 0)] at hlogLower
    have hthreshold := (le_max_right 0 (-2 * log (θ / 2))).trans hlog
    change -2 * log (θ / 2) ≤ log (log x) at hthreshold
    linarith

/-- The budget may be rounded down after clipping to the available span. -/
private theorem progressionMultiplier
    (B U : ℝ → ℝ)
    (hU : Tendsto U atTop atTop)
    (hUcap : ∀ᶠ x : ℝ in atTop, U x ≤ x)
    (hB : Tendsto (fun x : ℝ => B x * log (log (U x)) / log x) atTop atTop) :
    Tendsto (fun x : ℝ =>
      (⌊min (B x) (sqrt (U x) * log x)⌋₊ : ℝ) * log (log (U x)) / log x)
      atTop atTop := by
  have hG := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp hU
  have hS := Real.tendsto_sqrt_atTop.comp hU
  have hcap := hS.atTop_mul_atTop₀ hG
  refine tendsto_atTop.2 (fun t => ?_)
  let r := max t 1
  filter_upwards [hB.eventually_ge_atTop (2 * r), hcap.eventually_ge_atTop (2 * r),
    hG.eventually_ge_atTop (1 : ℝ), hU.eventually_gt_atTop 1, hUcap,
    eventually_gt_atTop (Real.exp 1)] with x hb hc hg hu huc hx
  have hlogx : 1 < log x := (Real.lt_log_iff_exp_lt
    ((Real.exp_pos 1).trans hx)).2 hx
  have hL : 0 < log x := by linarith
  have hh : 0 < log (log (U x)) := by dsimp at hg; linarith
  have hR : 0 < log (log (U x)) / log x := div_pos hh hL
  have hr : 1 ≤ r := le_max_right _ _
  let v := min (B x) (sqrt (U x) * log x)
  have hmv : 2 * r ≤ v * (log (log (U x)) / log x) := by
    dsimp [v]
    rcases le_total (B x) (sqrt (U x) * log x) with h | h
    · rw [min_eq_left h, ← mul_div_assoc]
      exact hb
    · rw [min_eq_right h]
      have he : sqrt (U x) * log x * (log (log (U x)) / log x)
          = sqrt (U x) * log (log (U x)) := by field_simp
      rw [he]
      exact hc
  have hRle : log (log (U x)) / log x ≤ 1 := by
    rw [div_le_iff₀ hL, one_mul]
    exact (Real.log_le_self (Real.log_pos hu).le).trans
      (Real.log_le_log (by linarith : 0 < U x) huc)
  have hv : 0 ≤ v := by
    by_contra! h
    exact (not_lt_of_ge (show 0 ≤ v * (log (log (U x)) / log x) by linarith)) (mul_neg_of_neg_of_pos h hR)
  have htwo : 2 ≤ v := by
    have hbound := mul_le_mul_of_nonneg_left hRle hv
    rw [mul_one] at hbound
    linarith
  have hround : v / 2 ≤ (⌊v⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one v]
  have hprod := mul_le_mul_of_nonneg_right hround hR.le
  change t ≤ (⌊v⌋₊ : ℝ) * log (log (U x)) / log x
  rw [mul_div_assoc]
  have hid : v / 2 * (log (log (U x)) / log x)
      = (v * (log (log (U x)) / log x)) / 2 := by ring
  rw [hid] at hprod
  linarith [le_max_left t (1 : ℝ)]

/-- Constructive direction of Theorem 3. Given the prime-supply lower bound,
an eventually admissible positive shift list within the budget misses a
fraction tending to zero on every prescribed block. The radius may exceed
the block length. -/
theorem densityOneCover_of_budget
    (θ : ℝ) (hθ : 0 < θ) (hθle : θ ≤ 1) (hsupply : ShortIntervalPrimeSupply θ)
    (D B : ℝ → ℝ) (hDcap : ∀ᶠ x : ℝ in atTop, D x ≤ x)
    (hD : Tendsto (fun x : ℝ => D x / log x) atTop atTop)
    (hB : Tendsto (fun x : ℝ => B x * log (log (D x / log x)) / log x) atTop atTop) :
    ∃ H : ℝ → Finset ℤ,
      (∀ᶠ x : ℝ in atTop, AdmissibleShifts (D x) (H x) ∧
        (∀ h ∈ H x, 0 < h) ∧ ((H x).card : ℝ) ≤ B x ∧
        0 < (primesInBlock x (x ^ θ)).card) ∧
      Tendsto (fun x : ℝ =>
        (((primesInBlock x (x ^ θ)) \ coveredPrimesInBlock x (x ^ θ) (H x)).card : ℝ) /
          (primesInBlock x (x ^ θ)).card) atTop (nhds 0) := by
  let Y := fun x : ℝ => x ^ θ
  let U := fun x : ℝ => min (D x) (Y x) / log x
  let g := fun x : ℝ => log (log (U x))
  let w := fun x : ℝ => primorial ⌊log (U x) / (4 * log 4)⌋₊
  let m := fun x : ℝ => ⌊min (B x) (sqrt (U x) * log x)⌋₊
  obtain ⟨c, hc, hP⟩ := hsupply
  obtain ⟨hU, hgcompare⟩ := clippedRadiusScale θ hθ D hDcap hD
  have hG := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp hU
  have hBpos : ∀ᶠ x : ℝ in atTop, 0 ≤ B x := by
    filter_upwards [hB.eventually_gt_atTop 0, hD.eventually_gt_atTop (Real.exp 1),
      eventually_gt_atTop (1 : ℝ)] with x hb hd hx
    have h5 : 1 < log (D x / log x) :=
      (Real.lt_log_iff_exp_lt ((Real.exp_pos 1).trans hd)).2 hd
    exact (pos_of_mul_pos_left ((div_pos_iff_of_pos_right (Real.log_pos hx)).mp hb)
      (Real.log_pos h5).le).le
  have hBclip : Tendsto (fun x : ℝ => B x * g x / log x) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (hB.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    filter_upwards [hgcompare, hBpos, eventually_gt_atTop (1 : ℝ)] with x hg hb hx
    change B x * log (log (D x / log x)) / log x / 2 ≤ B x * g x / log x
    rw [div_right_comm, mul_div_assoc (B x) _ (2 : ℝ)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg hb) (Real.log_pos hx).le
  have hUle : ∀ᶠ x : ℝ in atTop, U x ≤ x := by
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with x hx
    have hx0 := (Real.exp_pos 1).trans hx
    have hl := (Real.lt_log_iff_exp_lt hx0).2 hx
    apply (div_le_iff₀ (show 0 < log x by linarith)).2
    exact (min_le_right _ _).trans
      ((Real.rpow_le_self_of_one_le ((Real.one_lt_exp_iff.mpr zero_lt_one).trans hx).le
        hθle).trans (by nlinarith))
  have hmTop := progressionMultiplier B U hU hUle hBclip
  have hwpos (x : ℝ) : 0 < w x := primorial_pos _
  have hwC (x : ℝ) : 0 < (w x : ℝ) := by exact_mod_cast hwpos x
  have hspan : ∀ᶠ x : ℝ in atTop,
      0 < m x ∧ (w x : ℝ) ≤ sqrt (U x) ∧
      (w x : ℝ) ≤ x ∧ (m x : ℝ) ≤ B x ∧
      ((m x : ℝ) * (w x : ℝ) ≤ D x) := by
    filter_upwards [hU.eventually_ge_atTop 1, hUle, hmTop.eventually_gt_atTop 0,
      hBpos, eventually_gt_atTop (1 : ℝ)] with x hu huc hm hb hx
    have hl := Real.log_pos hx
    have hf : (m x : ℝ) ≤ min (B x) (sqrt (U x) * log x) :=
      Nat.floor_le (le_min hb (by positivity))
    have hm0 : 0 < m x := by
      apply Nat.pos_of_ne_zero
      intro hz
      change (m x : ℝ) * g x / log x > 0 at hm
      simp [hz] at hm
    have hws : (w x : ℝ) ≤ sqrt (U x) :=
      (Real.le_sqrt (hwC x).le (by linarith)).2 (primorial_log_cutoff_sq_le _ hu)
    have hss : sqrt (U x) * sqrt (U x) = U x := Real.mul_self_sqrt (by linarith)
    have hsx : sqrt (U x) ≤ U x := by
      nlinarith [Real.sqrt_nonneg (U x)]
    have hsd : (m x : ℝ) * (w x : ℝ) ≤ D x := calc
      _ ≤ (sqrt (U x) * log x) * sqrt (U x) :=
        mul_le_mul (hf.trans (min_le_right _ _)) hws (hwC x).le (by positivity)
      _ = U x * log x := by rw [mul_right_comm, hss]
      _ = min (D x) (Y x) := div_mul_cancel₀ _ hl.ne'
      _ ≤ _ := min_le_left _ _
    exact ⟨hm0, hws, hws.trans (hsx.trans huc), hf.trans (min_le_left _ _), hsd⟩
  have hPpos : ∀ᶠ x : ℝ in atTop, 0 < (primesInBlock x (Y x)).card := by
    filter_upwards [hP, eventually_gt_atTop (1 : ℝ)] with x hp hx
    have hpos := mul_pos hc (div_pos (Real.rpow_pos_of_pos (by linarith) θ) (Real.log_pos hx))
    have hcP : (0 : ℝ) < (primesInBlock x (Y x)).card := hpos.trans_le hp
    exact_mod_cast hcP
  refine ⟨fun x => densityProgression (w x) (m x), ?_, ?_⟩
  · filter_upwards [hspan, hPpos] with x hs hp
    have hpos (h : ℤ) (hh : h ∈ densityProgression (w x) (m x)) : 0 < h := by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hh
      have hjn : 0 < j := (mem_Icc.mp hj).1
      have hjz : (0 : ℤ) < j := by exact_mod_cast hjn
      have hwz : (0 : ℤ) < w x := by exact_mod_cast hwpos x
      exact Int.mul_pos hjz hwz
    refine ⟨?_, hpos, ?_, hp⟩
    · intro h hh
      have hhpos := hpos h hh
      have hhR : (0 : ℝ) < h := by exact_mod_cast hhpos
      refine ⟨ne_of_gt hhpos, ?_⟩
      rw [abs_of_pos hhR]
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hh
      push_cast
      apply le_trans _ hs.2.2.2.2
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Icc.mp hj).2) (hwC x).le
    · exact (by exact_mod_cast densityProgression_card_le (w x) (m x) :
          ((densityProgression (w x) (m x)).card : ℝ) ≤ m x).trans hs.2.2.2.1
  · obtain ⟨K, hK, hrat⟩ := primorial_cutoff_totient_ratio_upper
    have hsqrt := Real.tendsto_sqrt_atTop.comp hU
    have hlim := (hmTop.inv_tendsto_atTop.const_mul (2 * K / c)).add
      (hsqrt.inv_tendsto_atTop.const_mul (2 / c))
    have hzero :
        Tendsto (fun x : ℝ => (2 * K / c) * ((m x : ℝ) * g x / log x)⁻¹ +
          (2 / c) * (sqrt (U x))⁻¹) atTop (nhds 0) := by
      simpa only [mul_zero, add_zero, Pi.inv_apply, Function.comp_apply, m, g, U, Y] using hlim
    refine squeeze_zero' (Eventually.of_forall (fun x => by positivity)) ?_ hzero
    filter_upwards [hspan, hP, hPpos, hU.eventually_ge_atTop 1, hG.eventually_gt_atTop 0,
      hU.eventually hrat, eventually_gt_atTop (1 : ℝ)] with x hs hp hp0 hu hg hratx hx
    change 0 < g x at hg
    change ((w x).totient : ℝ) / w x ≤ K / g x at hratx
    have hL := Real.log_pos hx
    have hY : 0 < Y x := Real.rpow_pos_of_pos (by linarith) _
    have hY1 : 1 ≤ Y x := Real.one_le_rpow hx.le hθ.le
    have hwf := hwC x
    have hmf : (0 : ℝ) < m x := by exact_mod_cast hs.1
    have hpc : (0 : ℝ) < (primesInBlock x (Y x)).card := by exact_mod_cast hp0
    have hsq : sqrt (U x) * sqrt (U x) = U x := Real.mul_self_sqrt (by linarith)
    have hsqpos : 0 < sqrt (U x) := Real.sqrt_pos.2 (by linarith)
    have hUL : U x * log x ≤ Y x := by
      change (min _ _ / log x) * log x ≤ _
      rw [div_mul_cancel₀ _ hL.ne']
      exact min_le_right _ _
    have hmiss := densityProgression_missed_card_le x (Y x) (w x) (m x)
      (by linarith) hY.le (hwpos x) hs.1 hs.2.2.1
    have hh : 0 < c * (Y x / log x) := by positivity
    have hφ : ((w x).totient : ℝ) ≤ sqrt (U x) :=
      (by exact_mod_cast Nat.totient_le (w x) : ((w x).totient : ℝ) ≤ w x).trans hs.2.1
    have hfirst : (Y x + 1) / ((m x : ℝ) * w x) ≤
        2 * Y x / ((m x : ℝ) * w x) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hpart1 : (((w x).totient : ℝ) / w x) * (2 * log x / (c * m x)) ≤
        (2 * K / c) * ((m x : ℝ) * g x / log x)⁻¹ := by
      apply le_trans (mul_le_mul_of_nonneg_right hratx (by positivity))
      apply le_of_eq
      field_simp
    have hylo : 1 / (Y x / log x) ≤ 1 / U x :=
      div_le_div_of_nonneg_left zero_le_one (by linarith) ((le_div_iff₀ hL).2 hUL)
    have hpart2 : (2 / c) * (((w x).totient : ℝ) * (1 / (Y x / log x))) ≤
        (2 / c) * (sqrt (U x))⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (mul_le_mul hφ hylo (by positivity) hsqpos.le).trans_eq ?_
      calc
        sqrt (U x) * (1 / U x) = sqrt (U x) / U x := by ring
        _ = (sqrt (U x))⁻¹ := by
          apply (div_eq_iff (show U x ≠ 0 by linarith)).2
          field_simp
          simpa only [pow_two] using hsq
    calc
      _ ≤ (((w x).totient : ℝ) * ((Y x + 1) / ((m x : ℝ) * w x) + 2)) /
          ((primesInBlock x (Y x)).card : ℝ) :=
        div_le_div_of_nonneg_right hmiss hpc.le
      _ ≤ (((w x).totient : ℝ) * (2 * Y x / ((m x : ℝ) * w x) + 2)) /
          (c * (Y x / log x)) := by
        refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add hfirst (le_refl (2 : ℝ))) (show (0 : ℝ) ≤ (w x).totient by positivity)) hpc.le).trans ?_
        exact div_le_div_of_nonneg_left (by positivity) hh hp
      _ = (((w x).totient : ℝ) / w x) * (2 * log x / (c * m x)) +
          (2 / c) * (((w x).totient : ℝ) * (1 / (Y x / log x))) := by
        field_simp
      _ ≤ _ := add_le_add hpart1 hpart2

/-- On dyadic blocks the pinned prime number theorem supplies the prime
population, so the constructive direction has no short-interval input. -/
theorem densityOneCover_of_budget_dyadic
    (D B : ℝ → ℝ) (hDcap : ∀ᶠ x : ℝ in atTop, D x ≤ x)
    (hD : Tendsto (fun x : ℝ => D x / log x) atTop atTop)
    (hB : Tendsto (fun x : ℝ => B x * log (log (D x / log x)) / log x) atTop atTop) :
    ∃ H : ℝ → Finset ℤ,
      (∀ᶠ x : ℝ in atTop, AdmissibleShifts (D x) (H x) ∧
        (∀ h ∈ H x, 0 < h) ∧ ((H x).card : ℝ) ≤ B x ∧
        0 < (primesInBlock x x).card) ∧
      Tendsto (fun x : ℝ =>
        (((primesInBlock x x) \ coveredPrimesInBlock x x (H x)).card : ℝ) /
          (primesInBlock x x).card) atTop (nhds 0) := by
  simpa only [Real.rpow_one] using
    densityOneCover_of_budget 1 zero_lt_one le_rfl dyadicSupply_from_upstreamPNT D B hDcap hD hB

end PrimeShifts

#print axioms PrimeShifts.densityProgression_missed_card_le
#print axioms PrimeShifts.densityOneCover_of_budget
#print axioms PrimeShifts.densityOneCover_of_budget_dyadic
