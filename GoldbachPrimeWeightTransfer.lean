module
public import GoldbachCorrelationEnergy
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open Finset Filter Asymptotics
open scoped Topology

namespace Goldbach

/-- Sum over the same positive indices with integer or natural indexing. -/
theorem sum_int_interval_eq_nat_interval (h : ℕ) (f : ℤ → ℝ) :
    ∑ j ∈ Finset.Icc (1 : ℤ) (h : ℤ), f j =
      ∑ n ∈ Finset.Ioc (0 : ℕ) h, f (n : ℤ) := by
  apply Finset.sum_nbij' Int.toNat (fun n : ℕ => (n : ℤ))
  · intro j hj
    simp only [mem_Icc] at hj
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro n hn
    simp only [mem_Ioc] at hn
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j hj
    exact Int.toNat_of_nonneg (by have := (mem_Icc.mp hj).1; omega)
  · simp
  · intro j hj
    rw [Int.toNat_of_nonneg (by have := (mem_Icc.mp hj).1; omega)]

private theorem primeDeficit_sum (h : ℕ) :
    (∑ n ∈ Finset.Ioc (0 : ℕ) h,
        if n.Prime then Real.log (h : ℝ) - Real.log (n : ℝ) else 0) =
      (Nat.primeCounting h : ℝ) * Real.log (h : ℝ) - Chebyshev.theta (h : ℝ) := by
  rw [← sum_filter, sum_sub_distrib, sum_const, nsmul_eq_mul,
    Chebyshev.theta_eq_sum_primesLE_log, ← Nat.primesLE_card_eq_primeCounting]
  have hset : (Finset.Ioc 0 h).filter Nat.Prime = Nat.primesLE h := by
    ext n
    rw [Nat.primesLE_eq_filter_Icc_zero]
    simp only [mem_filter, mem_Ioc, mem_Icc, zero_le, true_and]
    exact ⟨fun hn => ⟨hn.1.2, hn.2⟩, fun hn => ⟨⟨hn.2.pos, hn.1⟩, hn.2⟩⟩
  rw [hset]

/-- A finite bound for the replacement mass by the global prime deficit,
proper prime powers and the excluded prime two. -/
theorem primeWeightReplacementMass_le (h : ℕ) (hh : 2 ≤ h) :
    (∑ j ∈ Finset.Icc (1 : ℤ) (h : ℤ), |primeWeightReplacementError h j|) ≤
      ((Nat.primeCounting h : ℝ) * Real.log (h : ℝ) - Chebyshev.theta (h : ℝ)) +
        (∑ n ∈ (Finset.Ioc 0 h).filter (fun n => ¬n.Prime), ArithmeticFunction.vonMangoldt n) +
        Real.log 2 := by
  classical
  rw [sum_int_interval_eq_nat_interval, ← primeDeficit_sum, sum_filter]
  have htwo : (2 : ℕ) ∈ Finset.Ioc 0 h := mem_Ioc.mpr ⟨by decide, hh⟩
  have heq : (∑ n ∈ Finset.Ioc 0 h, if n = 2 then Real.log 2 else 0) = Real.log 2 := by
    simp [Finset.sum_ite_eq', htwo]
  rw [← heq]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  obtain ⟨hn0, hnh⟩ := mem_Ioc.mp hn
  have hlog := Real.log_le_log (show (0 : ℝ) < n by positivity) (Nat.cast_le.mpr hnh)
  by_cases hp : n.Prime
  · by_cases h₂ : n = 2
    · subst n
      rw [show ((2 : ℕ) : ℤ) = 2 by rfl, primeWeightReplacement_on_two hh]
      simp [Nat.prime_two, abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
      exact hlog
    · simp [hp, h₂, primeWeightReplacement_on_odd_prime hp (by have := hp.two_le; omega) hnh,
        abs_of_nonneg (sub_nonneg.mpr hlog)]
  · have h₂ : n ≠ 2 := fun h => hp (h ▸ Nat.prime_two)
    have hpos : (1 : ℤ) ≤ (n : ℤ) := by omega
    have hupper : (n : ℤ) ≤ (h : ℤ) := by omega
    simp [hp, h₂, primeWeightReplacementError, hpos, hupper, oddPrimesUpTo,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

private theorem primeWeightReplacement_abs_le_log (h : ℕ) (hh : 1 ≤ h) (j : ℤ)
    (hj : j ∈ Finset.Icc (1 : ℤ) (h : ℤ)) :
    |primeWeightReplacementError h j| ≤ Real.log (h : ℝ) := by
  have hbounds : 1 ≤ j ∧ j ≤ (h : ℤ) := mem_Icc.mp hj
  have hpos : (0 : ℝ) < j.toNat := Nat.cast_pos.mpr (by omega)
  have hle : j.toNat ≤ h := by omega
  have hlog : 0 ≤ Real.log (h : ℝ) := Real.log_nonneg (by exact_mod_cast hh)
  have hM : ArithmeticFunction.vonMangoldt j.toNat ≤ Real.log (h : ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hpos (Nat.cast_le.mpr hle))
  have hn := @ArithmeticFunction.vonMangoldt_nonneg j.toNat
  rw [primeWeightReplacementError, ite_eq_left hbounds]
  split <;> rw [abs_le] <;> constructor <;> linarith

/-- The logarithmic saving in the replacement's absolute mass. -/
theorem primeWeightReplacementMass_eventually_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in atTop,
      (∑ j ∈ Finset.Icc (1 : ℤ) (h : ℤ), |primeWeightReplacementError h j|) ≤
        C * ((h : ℝ) / Real.log (h : ℝ)) := by
  obtain ⟨A, hA, hdefect⟩ := prime_log_defect_isBigO.exists_pos
  obtain ⟨B, hB, hpower⟩ := nonprime_mangoldt_sum_isBigO.exists_pos
  have hlog := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨A + B + 1, by positivity, ?_⟩
  have natTop : Tendsto (fun h : ℕ => (h : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [natTop.eventually hdefect.bound, natTop.eventually hpower.bound,
    natTop.eventually hlog, eventually_ge_atTop (4 : ℕ)] with h hdef hpow hlogh hh
  have hhR : (4 : ℝ) ≤ h := by exact_mod_cast hh
  have hL : 0 < Real.log (h : ℝ) := Real.log_pos (by linarith)
  have hsqrt : 0 ≤ Real.sqrt (h : ℝ) := Real.sqrt_nonneg _
  have hln : Real.log (h : ℝ) ≤ 1 / 2 * Real.sqrt (h : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hL.le, ← Real.sqrt_eq_rpow,
      abs_of_nonneg hsqrt] using hlogh
  have hsm : Real.sqrt (h : ℝ) ≤ (h : ℝ) / Real.log (h : ℝ) := by
    apply (le_div_iff₀ hL).mpr
    have hm := mul_le_mul_of_nonneg_left hln hsqrt
    have heq := Real.sq_sqrt (Nat.cast_nonneg h : (0 : ℝ) ≤ h)
    nlinarith
  have htwo : Real.log 2 ≤ (h : ℝ) / Real.log (h : ℝ) := by
    refine (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (?_ : (2 : ℝ) - 1 ≤ _)
    have hs : 1 ≤ Real.sqrt (h : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using hs.trans hsm
  have hdef' : (Nat.primeCounting h : ℝ) * Real.log (h : ℝ) - Chebyshev.theta (h : ℝ) ≤
      A * ((h : ℝ) / Real.log (h : ℝ)) := by
    refine (le_abs_self _).trans ?_
    simpa only [Nat.floor_natCast, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg h) hL.le)] using hdef
  have hpow' : (∑ n ∈ (Finset.Ioc 0 h).filter (fun n => ¬n.Prime),
        ArithmeticFunction.vonMangoldt n) ≤ B * Real.sqrt (h : ℝ) := by
    refine (le_abs_self _).trans ?_
    simpa only [Nat.floor_natCast, Real.norm_eq_abs,
      abs_of_nonneg hsqrt] using hpow
  have hb := (hpow'.trans (mul_le_mul_of_nonneg_left hsm hB.le))
  have hmass := primeWeightReplacementMass_le h (by omega)
  linarith

/-- The square mass of the replacement is of order at most the cutoff. -/
theorem primeWeightReplacementSquareMass_eventually_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in atTop,
      (∑ j ∈ Finset.Icc (1 : ℤ) (h : ℤ), (primeWeightReplacementError h j)^2) ≤ C * h := by
  obtain ⟨C, hC, hmass⟩ := primeWeightReplacementMass_eventually_le
  refine ⟨C, hC, ?_⟩
  filter_upwards [hmass, eventually_ge_atTop (2 : ℕ)] with h hm hh
  have hL : 0 < Real.log (h : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < h by omega))
  calc
    _ ≤ ∑ j ∈ Finset.Icc (1 : ℤ) (h : ℤ),
          Real.log (h : ℝ) * |primeWeightReplacementError h j| := by
      apply sum_le_sum
      intro j hj
      rw [← sq_abs, pow_two]
      exact mul_le_mul_of_nonneg_right
        (primeWeightReplacement_abs_le_log h (by omega) j hj) (abs_nonneg _)
    _ = Real.log (h : ℝ) * ∑ j ∈ Finset.Icc (1 : ℤ) (h : ℤ),
          |primeWeightReplacementError h j| := by rw [mul_sum]
    _ ≤ Real.log (h : ℝ) * (C * ((h : ℝ) / Real.log (h : ℝ))) :=
      mul_le_mul_of_nonneg_left hm hL.le
    _ = C * h := by field_simp

/-- The replacement alone has squared autocorrelation energy
bounded by `O(h³ / log² h)`. -/
theorem primeWeightReplacementEnergy_eventually_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in atTop,
      (∑ d ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
        (autocorr (primeWeightReplacementError h) h d) ^ 2) ≤
        C * ((h : ℝ) ^ 3 / (Real.log (h : ℝ)) ^ 2) := by
  obtain ⟨A, hA, hmass⟩ := primeWeightReplacementMass_eventually_le
  obtain ⟨B, hB, hsq⟩ := primeWeightReplacementSquareMass_eventually_le
  refine ⟨A ^ 2 * B, by positivity, ?_⟩
  filter_upwards [hmass, hsq, eventually_ge_atTop (2 : ℕ)] with h ha hb hh
  have hL : 0 < Real.log (h : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < h by omega))
  calc
    _ ≤ _ := primeWeightReplacementEnergy_le h
    _ ≤ (A * ((h : ℝ) / Real.log (h : ℝ))) ^ 2 * (B * h) := by gcongr
    _ = _ := by field_simp

end Goldbach
