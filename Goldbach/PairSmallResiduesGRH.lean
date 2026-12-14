module
public import Goldbach.PairAnalyticSupplyRH

@[expose] public section

/-! # Small-prime frequencies for both Goldbach count projections -/

namespace Goldbach
open Filter Finset Real PrimeShifts
open scoped Topology

private theorem odd_prime_class_error (n q a : ℕ) (ha : a < q) :
    |((smallPrimeResidue n q a).card : ℝ) - primeClassPrefix q a n| ≤ 1 := by
  let P := (Iic n).filter (fun p : ℕ => p.Prime ∧ (q:ℤ) ∣ (p:ℤ)-a)
  let R := smallPrimeResidue n q a
  have hsub : R ⊆ P := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hn, hpr⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_Iic.mpr (mem_Icc.mp hn).2,hpr,Nat.modEq_iff_dvd.mp ?_⟩
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt ha] using he.symm
  have hsup : P ⊆ insert 2 R := by
    intro p hp
    obtain ⟨hn,hpr,hd⟩ := mem_filter.mp hp
    have ht := hpr.two_le
    refine mem_insert.mpr (or_iff_not_imp_left.mpr fun hne => ?_)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,mem_Iic.mp hn⟩,hpr⟩,?_⟩
    have hm : a ≡ p [MOD q] := Nat.modEq_iff_dvd.mpr hd
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt ha] using hm.symm
  have hlo : (R.card:ℝ) ≤ P.card := Nat.cast_le.mpr (card_le_card hsub)
  have hup : (P.card:ℝ) ≤ R.card + 1 := by
    exact_mod_cast (card_le_card hsup).trans (card_insert_le 2 R)
  change |(R.card:ℝ) - P.card| ≤ 1
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem odd_prime_class_noncoprime {q a : ℕ} (hq : 0 < q)
    (ha : ¬ a.Coprime q) (n : ℕ) : (smallPrimeResidue n q a).card ≤ q := by
  have hs : smallPrimeResidue n q a ⊆ Icc 1 q := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    have hpr := (mem_filter.mp hp).2
    have hn : ¬ p.Coprime q := by
      rw [← he] at ha
      simp only [Nat.coprime_iff_gcd_eq_one] at ha ⊢
      rw [← Nat.gcd_rec q p, Nat.gcd_comm q p] at ha
      exact ha
    have hd : p ∣ q := by
      by_contra hnd
      exact hn (hpr.coprime_iff_not_dvd.mpr hnd)
    exact mem_Icc.mpr ⟨hpr.pos,Nat.le_of_dvd hq hd⟩
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hs

private theorem odd_prime_class_total (n : ℕ) :
    smallPrimeResidue n 1 0 = oddPrimesUpTo n := by
  ext p
  simp [smallPrimeResidue,Nat.mod_one]

/-- Subtract the full prime total using the same endpoint and centering.
The prime two contributes at most one to each count. -/
theorem smallPrimeResidue_error_grh (h : DirichletGRH) (w a : ℕ) (ha : a < primorial w) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      |((smallPrimeResidue n (primorial w) a).card:ℝ) -
        reducedClassMass (primorial w) a * (oddPrimesUpTo n).card| ≤ K * (√(n:ℝ) * log n) := by
  let q := primorial w
  have hq : 0 < q := primorial_pos w
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨F,C,hC,hest⟩ := fixedPrimorial_error_grh h w
  refine ⟨2*C+2*q+4,by positivity,?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hest,ht.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1)] with n hh hn hl
  have hs : 1 ≤ √(n:ℝ)*log n := one_le_mul_of_one_le_of_one_le
    (Real.le_sqrt_of_sq_le (by simpa only [one_pow] using hn)) hl
  change |((smallPrimeResidue n q a).card:ℝ) - reducedClassMass q a * (oddPrimesUpTo n).card| ≤ _
  by_cases hc : a.Coprime q
  · have h₁ := (abs_sub_le ((smallPrimeResidue n q a).card:ℝ) (primeClassPrefix q a n)
        (F n / q.totient)).trans (add_le_add (odd_prime_class_error n q a ha)
          (hh q hq dvd_rfl a hc))
    have h₂ := (abs_sub_le ((smallPrimeResidue n 1 0).card:ℝ) (primeClassPrefix 1 0 n)
        (F n / Nat.totient 1)).trans (add_le_add (odd_prime_class_error n 1 0 (by decide))
          (hh 1 (by decide) (one_dvd _) 0 (by decide)))
    rw [odd_prime_class_total,Nat.totient_one,Nat.cast_one,div_one,abs_sub_comm] at h₂
    have hφ : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
    have h₃ : |F n / q.totient - (oddPrimesUpTo n).card / (q.totient:ℝ)| ≤
        1+(C*√(n:ℝ)*log n+2*1) := by
      rw [← sub_div,abs_div,abs_of_pos (by linarith : (0:ℝ) < q.totient)]
      exact (div_le_self (abs_nonneg _) hφ).trans h₂
    rw [reducedClassMass, ite_eq_left hc,one_div,inv_mul_eq_div]
    refine (abs_sub_le _ (F n/q.totient) _).trans ((add_le_add h₁ h₃).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ 2*q+4 by positivity)]
  · rw [reducedClassMass,ite_eq_right hc,zero_mul,sub_zero,abs_of_nonneg (by positivity)]
    have hcount : ((smallPrimeResidue n q a).card:ℝ) ≤ q :=
      Nat.cast_le.mpr (odd_prime_class_noncoprime hq hc n)
    exact hcount.trans ((show (q:ℝ) ≤ 2*C+2*q+4 by linarith).trans
      (le_mul_of_one_le_right (by positivity) hs))

theorem smallPrimeResidueFrequencies_grh (hg : DirichletGRH) {h : ℝ → ℕ}
    (hh : Tendsto h atTop atTop) : SmallPrimeResidueFrequencies h := by
  intro w _ a ha
  obtain ⟨K,hK,he⟩ := smallPrimeResidue_error_grh hg w a (mem_range.mp ha)
  let m := reducedClassMass (primorial w) a
  let N := fun n : ℕ => (n:ℝ)/log n
  let r := fun n : ℕ => ((smallPrimeResidue n (primorial w) a).card:ℝ)
  let t := fun n : ℕ => ((oddPrimesUpTo n).card:ℝ)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hmain : Tendsto (fun n => t n/N n) atTop (𝓝 1) := tendsto_oddPrimesUpTo_card_div_pnt
  have he₀ := ((isLittleO_log_rpow_rpow_atTop ((2:ℕ):ℝ)
    (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp ht).const_mul K
  rw [mul_zero] at he₀
  have hscale : Tendsto (fun n : ℕ => K*(√(n:ℝ)*log n)/N n) atTop (𝓝 0) := by
    refine he₀.congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 1)] with n hn
    have hn0 : 0 < (n:ℝ) := by linarith
    have hl := log_pos hn
    change K * (log n ^ ((2:ℕ):ℝ) / (n:ℝ) ^ (1/2:ℝ)) = _
    rw [Real.rpow_natCast,← sqrt_eq_rpow]
    unfold N
    have hs := Real.sqrt_pos.mpr hn0
    field_simp
    nlinarith [Real.sq_sqrt hn0.le]
  have herror : Tendsto (fun n => (r n-m*t n)/N n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_ hscale
    filter_upwards [he, ht.eventually (eventually_gt_atTop 1)] with n hn hn'
    have hpos : 0 < N n := div_pos (by linarith) (log_pos hn')
    rw [abs_div,abs_of_pos hpos]
    exact div_le_div_of_nonneg_right hn hpos.le
  have hfreq := (herror.add (hmain.const_mul m)).div hmain (by norm_num)
  rw [mul_one,zero_add,div_one] at hfreq
  suffices hf : Tendsto (fun n => r n / t n) atTop (𝓝 m) from hf.comp hh
  refine hfreq.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 1)] with n hn
  have hn₀ : 0 < N n := div_pos (by linarith) (log_pos hn)
  change ((r n-m*t n)/N n + m*(t n/N n))/(t n/N n) = r n/t n
  rw [← mul_div_assoc,← add_div,sub_add_cancel,div_div_div_cancel_right₀ hn₀.ne']

end Goldbach
