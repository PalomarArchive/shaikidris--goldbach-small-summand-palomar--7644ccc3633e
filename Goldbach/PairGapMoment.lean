module
public import Goldbach.PairMajorantCorrelations
public import Goldbach.PairSieveProduct
public import Goldbach.Theorem1Assembly
public import Mathlib.Data.Int.NatAbs
@[expose] public section

/-! # Gap means over the small prime pairs -/

namespace Goldbach

open Finset Filter
open scoped Topology

private theorem sum_orderedDistinct_eq_twice_increasing (P : Finset ℕ) (F : ℕ → ℝ) :
    (∑ p ∈ P, ∑ q ∈ P, if p = q then 0 else F ((p : ℤ) - q).natAbs) =
      2 * ∑ p ∈ P, ∑ q ∈ P, if p < q then F (q - p) else 0 := by
  have hpoint (p q : ℕ) :
      (if p = q then 0 else F ((p : ℤ) - q).natAbs) =
        (if p < q then F (q - p) else 0) + (if q < p then F (p - q) else 0) := by
    rcases lt_trichotomy p q with hlt | heq | hgt
    · simp [hlt, hlt.ne, hlt.not_gt, Int.natAbs_natCast_sub_natCast_of_le hlt.le]
    · subst q
      simp
    · simp [hgt, hgt.ne.symm, hgt.not_gt, Int.natAbs_natCast_sub_natCast_of_ge hgt.le]
  simp only [hpoint, sum_add_distrib]
  have hswap :
      (∑ p ∈ P, ∑ q ∈ P, if q < p then F (p - q) else 0) =
        ∑ p ∈ P, ∑ q ∈ P, if p < q then F (q - p) else 0 := sum_comm
  rw [hswap, two_mul]

/-- Evaluating the distinct-pair mean by positive gaps gives exactly two
orientations of the small-prime pair count. -/
theorem distinctSmallPrimeGapMean_eq_gapSum (h : ℕ) (F : ℕ → ℝ) :
    distinctSmallPrimeGapMean h F =
      (2 / ((oddPrimesUpTo h).card : ℝ)^2) *
        ∑ d ∈ Icc 1 h, (smallPrimePairCount h d : ℝ) * F d := by
  let P := oddPrimesUpTo h
  let D := Icc 1 h
  let A := (P ×ˢ P).filter (fun pq => pq.1 < pq.2)
  let B := D.sigma (fun d => P.filter (fun p => p + d ∈ P))
  have hsum : (∑ pq ∈ A, F (pq.2 - pq.1)) = ∑ dp ∈ B, F dp.1 := by
    apply sum_nbij' (fun pq : ℕ × ℕ => (⟨pq.2 - pq.1, pq.1⟩ : Σ _ : ℕ, ℕ))
      (fun dp : Σ _ : ℕ, ℕ => ((dp.2, dp.2 + dp.1) : ℕ × ℕ))
    · rintro ⟨p, q⟩ hpq
      obtain ⟨hmem, hlt⟩ := mem_filter.mp hpq
      obtain ⟨hp, hq⟩ := mem_product.mp hmem
      have hqH := (mem_Icc.mp (mem_filter.mp hq).1).2
      change p < q at hlt
      change q ≤ h at hqH
      have hd : 1 ≤ q - p ∧ q - p ≤ h := ⟨by omega, by omega⟩
      change (⟨q - p, p⟩ : Σ _ : ℕ, ℕ) ∈ B
      exact mem_sigma.mpr ⟨mem_Icc.mpr hd, mem_filter.mpr ⟨hp, by rwa [Nat.add_sub_of_le hlt.le]⟩⟩
    · rintro ⟨d, p⟩ hdp
      obtain ⟨hd, hmem⟩ := mem_sigma.mp hdp
      obtain ⟨hp, hq⟩ := mem_filter.mp hmem
      have hd0 := (mem_Icc.mp hd).1
      change 1 ≤ d at hd0
      change (p, p + d) ∈ A
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hp, hq⟩, show p < p+d by omega⟩
    · rintro ⟨p, q⟩ hpq
      have hlt := (mem_filter.mp hpq).2
      change p < q at hlt
      change (p, p + (q - p)) = (p, q)
      rw [Nat.add_sub_of_le hlt.le]
    · rintro ⟨d, p⟩ _
      change (⟨p + d - p, p⟩ : Σ _ : ℕ, ℕ) = ⟨d, p⟩
      rw [Nat.add_sub_cancel_left]
    · intro _ _
      rfl
  have hA :
      (∑ pq ∈ A, F (pq.2 - pq.1)) = ∑ p ∈ P, ∑ q ∈ P, if p < q then F (q - p) else 0 := by
    rw [show A = (P ×ˢ P).filter (fun pq => pq.1 < pq.2) from rfl, sum_filter, sum_product]
  have hB : (∑ dp ∈ B, F dp.1) = ∑ d ∈ D, (smallPrimePairCount h d : ℝ) * F d := by
    rw [show B = D.sigma (fun d => P.filter (fun p => p + d ∈ P)) from rfl, sum_sigma]
    apply sum_congr rfl
    intro d _
    simp only [sum_const, nsmul_eq_mul, smallPrimePairCount, P]
  unfold distinctSmallPrimeGapMean
  rw [sum_orderedDistinct_eq_twice_increasing, ← hA, hsum, hB]
  dsimp only [D]
  ring

private theorem smallPrimePairCount_eq_zero_of_not_even (h d : ℕ) (hd : ¬ Even d) :
    smallPrimePairCount h d = 0 := by
  unfold smallPrimePairCount
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hpP, hqP⟩ := mem_filter.mp hp
  obtain ⟨hpR, hpPrime⟩ := mem_filter.mp hpP
  obtain ⟨hqR, hqPrime⟩ := mem_filter.mp hqP
  have hp3 := (mem_Icc.mp hpR).1
  have hq3 := (mem_Icc.mp hqR).1
  obtain ⟨a, ha⟩ := hpPrime.odd_of_ne_two (by omega)
  obtain ⟨b, hb⟩ := hqPrime.odd_of_ne_two (by omega)
  exact hd ⟨b - a, by omega⟩

/-- Cauchy--Schwarz transfers the even-integer `L²` approximation of
two gap profiles to their average over distinct small prime pairs. -/
theorem distinctSmallPrimeGapMean_sub_le (h : ℕ) (hh : 0 < h) (F G : ℕ → ℝ) :
    |distinctSmallPrimeGapMean h F - distinctSmallPrimeGapMean h G| ≤
      (2 / ((oddPrimesUpTo h).card : ℝ)^2) *
        Real.sqrt (∑ d ∈ Icc 1 h, (smallPrimePairCount h d : ℝ)^2) *
        Real.sqrt ((h : ℝ) * blockL2Sq 1 h (fun d => F d - G d)) := by
  let D := Icc 1 h
  let D' := D.filter Even
  let A := fun d => (smallPrimePairCount h d : ℝ)
  let V := fun d => F d - G d
  let scale := 2 / ((oddPrimesUpTo h).card : ℝ)^2
  have hscale : 0 ≤ scale := by positivity
  rw [distinctSmallPrimeGapMean_eq_gapSum h F, distinctSmallPrimeGapMean_eq_gapSum h G, ← mul_sub]
  have hE : D' ⊆ evenBlock 1 h := by
    intro d hd
    obtain ⟨hr, he⟩ := mem_filter.mp hd
    obtain ⟨hdlo, hdhi⟩ := mem_Icc.mp hr
    have hd1 : 1 < d := by
      obtain ⟨k, hk⟩ := he
      omega
    exact mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨by simpa only [Nat.floor_one] using hd1,
        Nat.le_floor (by exact_mod_cast (show d ≤ 1 + h by omega))⟩, he⟩
  have hsum : (∑ d ∈ D, A d * V d) = ∑ d ∈ D', A d * V d := by
    symm
    apply sum_subset (filter_subset _ _)
    intro d hd hnot
    have hn : ¬ Even d := fun he => hnot (mem_filter.mpr ⟨hd, he⟩)
    simp [A, smallPrimePairCount_eq_zero_of_not_even h d hn]
  have hleft : (∑ d ∈ D, A d * F d) - (∑ d ∈ D, A d * G d) = ∑ d ∈ D', A d * V d := by
    rw [← sum_sub_distrib, ← hsum]
    exact sum_congr rfl (fun d _ => (mul_sub _ _ _).symm)
  change |scale * ((∑ d ∈ D, A d * F d) - (∑ d ∈ D, A d * G d))| ≤
    scale * Real.sqrt (∑ d ∈ D, A d ^ 2) *
      Real.sqrt ((h : ℝ) * blockL2Sq 1 h V)
  rw [hleft, abs_mul, abs_of_nonneg hscale, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hscale
  calc
    _ ≤ ∑ d ∈ D', |A d * V d| := abs_sum_le_sum_abs _ _
    _ = ∑ d ∈ D', A d * |V d| := by
      apply sum_congr rfl
      intro d _
      rw [abs_mul, abs_of_nonneg (show 0 ≤ A d from Nat.cast_nonneg _)]
    _ ≤ Real.sqrt (∑ d ∈ D', A d ^ 2) * Real.sqrt (∑ d ∈ D', (V d) ^ 2) := by
      simpa only [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt D' A (fun d => |V d|)
    _ ≤ _ := by
      have ha : (∑ d ∈ D', A d ^ 2) ≤ ∑ d ∈ D, A d ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      have hb : (∑ d ∈ D', (V d) ^ 2) ≤ (h : ℝ) * blockL2Sq 1 h V := by
        have he := sum_le_sum_of_subset_of_nonneg hE (fun d _ _ => sq_nonneg (V d))
        have hhR : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
        simpa only [blockL2Sq, one_div, mul_inv_cancel_left₀ hhR] using he
      exact mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)


/-- Uniform transfer of a square approximation on the even gap
interval to the prime-pair mean. -/
theorem distinctSmallPrimeGapMean_sub_le_blockL2Sq :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in atTop, ∀ F G : ℕ → ℝ,
      |distinctSmallPrimeGapMean h F - distinctSmallPrimeGapMean h G| ≤
        C * Real.sqrt (blockL2Sq 1 h (fun d => F d - G d)) := by
  obtain ⟨T, C, hT, hC, hcount⟩ := sum_smallPrimePairCount_sq_le
  let R : ℕ → ℝ := fun h => (h : ℝ) / Real.log h
  let K : ℕ → ℝ := fun h => (oddPrimesUpTo h).card
  have hPNT : Tendsto (fun h => K h / R h) atTop (𝓝 1) := tendsto_oddPrimesUpTo_card_div_pnt
  have hnT : ∀ᶠ h : ℕ in atTop, T ≤ (h : ℝ) :=
    (show Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop from tendsto_natCast_atTop_atTop).eventually_ge_atTop T
  refine ⟨8 * Real.sqrt C, by positivity, ?_⟩
  filter_upwards [hPNT.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)),
    hnT, eventually_ge_atTop (2 : ℕ)] with h hratio hhT hh F G
  have hhpos : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  have hR : 0 < R h := div_pos hhpos (Real.log_pos (by exact_mod_cast (show 1 < h by omega)))
  have hhalf : R h / 2 < K h := by
    have hr := (lt_div_iff₀ hR).mp hratio
    linarith
  have hK : 0 < K h := by linarith
  let D := Icc 1 h
  let A := fun d => (smallPrimePairCount h d : ℝ)
  let V := fun d => F d - G d
  let E := blockL2Sq 1 h V
  have hE : 0 ≤ E := by
    dsimp only [E, blockL2Sq]
    exact mul_nonneg (by positivity) (sum_nonneg fun d _ => sq_nonneg (V d))
  have hA : (∑ d ∈ D, A d ^ 2) ≤ C * (R h)^4 / (h : ℝ) := hcount h hhT
  have hP : (∑ d ∈ D, A d ^ 2) * ((h : ℝ) * E) ≤ C * (R h)^4 * E := by
    refine (mul_le_mul_of_nonneg_right hA (by positivity)).trans_eq ?_
    field_simp
  have hS : Real.sqrt (∑ d ∈ D, A d ^ 2) * Real.sqrt ((h : ℝ) * E) ≤
      (R h)^2 * Real.sqrt C * Real.sqrt E := by
    rw [← Real.sqrt_mul (sum_nonneg fun d _ => sq_nonneg (A d))]
    refine (Real.sqrt_le_sqrt hP).trans_eq ?_
    rw [show C * (R h)^4 * E = ((R h)^2)^2 * (C * E) by ring,
      Real.sqrt_mul (sq_nonneg ((R h)^2)), Real.sqrt_sq (sq_nonneg (R h)),
      Real.sqrt_mul hC.le, mul_assoc]
  have hs : 2 / (K h)^2 * (R h)^2 ≤ 8 := by
    have hr := pow_le_pow_left₀ hR.le (show R h ≤ 2 * K h by linarith) 2
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hK)]
    nlinarith
  have hbound := distinctSmallPrimeGapMean_sub_le h (by omega) F G
  change _ ≤ 8 * Real.sqrt C * Real.sqrt E
  refine hbound.trans ?_
  change 2 / (K h)^2 * Real.sqrt (∑ d ∈ D, A d ^ 2) * Real.sqrt ((h : ℝ) * E) ≤ _
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hS (by positivity)).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

private theorem blockL2Sq_one_primorialApprox_sub_singularSeries_small {ε : ℝ} (hε : 0 < ε) :
    ∃ w₀ : ℕ, 3 ≤ w₀ ∧ ∀ w : ℕ, w₀ ≤ w → ∀ᶠ h : ℕ in atTop,
      blockL2Sq 1 h (fun d => primorialApprox w d - singularSeries d) < ε := by
  let A := fun w : ℕ => 8 * (twinPrimePartial w - twinPrimeConst)^2
  let B := fun w : ℕ => 8 * Real.exp 18 * (Real.exp (18 / ((w : ℝ) - 1)) - 1)
  have hA : Tendsto A atTop (𝓝 0) := by
    have h := tendsto_twinPrimePartial.sub (tendsto_const_nhds (x := twinPrimeConst))
    simpa [A] using (h.pow 2).const_mul 8
  have hB : Tendsto B atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hnm : Tendsto (fun n : ℕ => (n : ℝ) - 1) atTop atTop :=
      hnat.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
    have hdiv : Tendsto (fun w : ℕ => 18 / ((w : ℝ) - 1)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (18 : ℝ))).div_atTop hnm
    have hexp := ((Real.continuous_exp.tendsto 0).comp hdiv).sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa only [B, Function.comp_apply, Real.exp_zero, sub_self, mul_zero] using
      hexp.const_mul (8 * Real.exp 18)
  have hsum := (hA.mul_const (Real.exp 18)).add hB
  simp only [zero_mul, zero_add] at hsum
  obtain ⟨t, ht⟩ := eventually_atTop.mp
    (hsum.eventually (Iio_mem_nhds (show 0 < ε / 2 by positivity)))
  refine ⟨max t 3, le_max_right _ _, ?_⟩
  intro w hw
  have hw3 : 3 ≤ w := (le_max_right _ _).trans hw
  have hsmall : A w * Real.exp 18 + B w < ε / 2 := ht w ((le_max_left _ _).trans hw)
  let C := (A w + 8) * (9 / 2 : ℝ)
  have hC : 0 < C := by dsimp only [C, A]; positivity
  have htop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun h : ℕ => (1 + Real.log ((h : ℝ) + h))^4 / (h : ℝ)) atTop (𝓝 0) := by
    have ht := (tendsto_log_pow4_div_rpow (θ := 1) (by norm_num) le_rfl).comp htop
    refine ht.congr fun h => ?_
    change (1 + Real.log ((h : ℝ) + (h : ℝ) ^ (1 : ℝ)))^4 / (h : ℝ) ^ (1 : ℝ) = _
    rw [Real.rpow_one]
  filter_upwards [hlog.eventually (Iio_mem_nhds (show 0 < ε / (2 * C) by positivity)),
    eventually_ge_atTop (1 : ℕ)] with h hh hh1
  have hpos : 0 < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have he := blockL2Sq_primorialApprox_sub_singularSeries_le hw3 (X := 1) (Y := (h : ℝ)) le_rfl hpos
  have hLog :
      (1 + Real.log (1 + (h : ℝ)))^4 / (h : ℝ) ≤
        (1 + Real.log ((h : ℝ) + h))^4 / (h : ℝ) := by
    have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh1
    have hm := Real.log_le_log (show 0 < 1 + (h : ℝ) by positivity)
      (show 1 + (h : ℝ) ≤ (h : ℝ) + h by linarith)
    have hbase : 0 ≤ 1 + Real.log (1 + (h : ℝ)) := by
      have h := Real.log_nonneg (show (1 : ℝ) ≤ 1 + (h : ℝ) by linarith)
      linarith
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hbase (by linarith) 4) hpos.le
  have htail : C * ((1 + Real.log (1 + (h : ℝ)))^4 / (h : ℝ)) < ε / 2 := by
    have ht := (lt_div_iff₀ (show 0 < 2 * C by positivity)).mp (hLog.trans_lt hh)
    linarith
  calc
    _ ≤ _ := he
    _ = A w * Real.exp 18 + B w + C * ((1 + Real.log (1 + (h : ℝ)))^4 / (h : ℝ)) := by
      dsimp only [A, B, C]
      ring
    _ < _ := by linarith

/-- The singular series can be replaced uniformly eventually by the
finite primorial approximation in the distinct-small-prime gap mean. -/
theorem distinctSmallPrimeGapMean_approx_small {ε : ℝ} (hε : 0 < ε) :
    ∃ w₀ : ℕ, 3 ≤ w₀ ∧ ∀ w : ℕ, w₀ ≤ w → ∀ᶠ h : ℕ in atTop,
      |distinctSmallPrimeGapMean h (primorialApprox w) -
        distinctSmallPrimeGapMean h singularSeries| < ε := by
  obtain ⟨C, hC, hbound⟩ := distinctSmallPrimeGapMean_sub_le_blockL2Sq
  obtain ⟨w₀, hw₀, hsmall⟩ := blockL2Sq_one_primorialApprox_sub_singularSeries_small
    (show 0 < (ε / C)^2 by positivity)
  refine ⟨w₀, hw₀, ?_⟩
  intro w hw
  filter_upwards [hbound, hsmall w hw] with h hb hs
  have hroot := Real.sqrt_lt_sqrt (show 0 ≤ blockL2Sq 1 h
    (fun d => primorialApprox w d - singularSeries d) by
      unfold blockL2Sq
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)) hs
  rw [Real.sqrt_sq (div_nonneg hε.le hC.le)] at hroot
  exact (hb _ _).trans_lt (by
    calc
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hroot hC
      _ = ε := by field_simp)

#print axioms sum_smallPrimePairCount_sq_le
#print axioms distinctSmallPrimeGapMean_eq_gapSum
#print axioms distinctSmallPrimeGapMean_sub_le
#print axioms distinctSmallPrimeGapMean_sub_le_blockL2Sq
#print axioms distinctSmallPrimeGapMean_approx_small

end Goldbach
