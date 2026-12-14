module
public import PrimeShifts.PrimePairRealBlocks
public import PrimeShifts.SingularMomentTail
public import Mathlib.Data.Finset.Sigma
@[expose] public section

/-!
# Uniform upper prime count from the pair sieve

Grouping increasing pairs of primes in a real block by their difference
recovers an upper bound for the number of primes in that block.
-/

namespace Goldbach

open Finset PrimeShifts

private theorem choose_primeCount_le_sum_shiftCounts (X Y : ℝ) :
    (primesInBlock X Y).card.choose 2 ≤
      ∑ d ∈ Icc 1 (naturalBlockLength X Y), (coveredBySingleShift X Y (d : ℤ)).card := by
  let primes := primesInBlock X Y
  let pairs := (primes ×ˢ primes).filter (fun pair => pair.1 < pair.2)
  let shifts := Icc 1 (naturalBlockLength X Y)
  let starts := fun d : ℕ => coveredBySingleShift X Y (d : ℤ)
  let encode (pair : ℕ × ℕ) : Σ _ : ℕ, ℕ := ⟨pair.2 - pair.1, pair.1⟩
  have hinj : pairs.card ≤ (shifts.sigma starts).card := by
    apply card_le_card_of_injOn encode
    · rintro ⟨p, q⟩ hpq
      change (p, q) ∈ pairs at hpq
      obtain ⟨hprimes, hp_lt⟩ := mem_filter.mp hpq
      obtain ⟨hp, hq⟩ := mem_product.mp hprimes
      have hp_left := (mem_Ioc.mp (mem_filter.mp hp).1).1
      have hq_right := (mem_Ioc.mp (mem_filter.mp hq).1).2
      have hq_prime := (mem_filter.mp hq).2
      dsimp only at hp_lt hp_left hq_right hq_prime
      change encode (p, q) ∈ shifts.sigma starts
      refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨by dsimp [encode]; omega, ?_⟩, ?_⟩
      · dsimp [encode, naturalBlockLength]
        omega
      · have hinteger : (p : ℤ) + ((q - p : ℕ) : ℤ) = (q : ℤ) := by
          rw [← Int.natCast_add, show p + (q - p) = q by omega]
        change p ∈ coveredBySingleShift X Y ((q - p : ℕ) : ℤ)
        exact mem_filter.mpr ⟨hp, by simpa [hinteger] using hq_prime⟩
    · rintro ⟨p, q⟩ hp ⟨a, b⟩ ha heq
      change (p, q) ∈ pairs at hp
      change (a, b) ∈ pairs at ha
      have hp_lt : p < q := (mem_filter.mp hp).2
      have ha_lt : a < b := (mem_filter.mp ha).2
      have hstart : p = a := congrArg Sigma.snd heq
      have hshift : q - p = b - a := congrArg Sigma.fst heq
      have htarget : q = b := by omega
      exact Prod.ext hstart htarget
  rw [card_sigma] at hinj
  simpa only [pairs, card_product_filter_lt, primes, starts, shifts] using hinj

/-- Uniform upper bound of order `Y / log Y` for the prime count in a real
block of length `Y`, independent of the nonnegative starting point. -/
theorem primeCount_realBlock_le :
    ∃ T C : ℝ, 0 < T ∧ 0 < C ∧ ∀ X Y : ℝ, 0 ≤ X → T ≤ Y →
      ((primesInBlock X Y).card : ℝ) ≤ C * (Y / Real.log Y) := by
  obtain ⟨threshold, sieve⟩ := real_blocks_all_integer_shifts
  let momentConstant := (singularFactor (_root_.primorial 3))^2 * Real.exp 8
  have hmomentConstant : 0 < momentConstant :=
    mul_pos (sq_pos_of_pos (singularFactor_pos _)) (Real.exp_pos _)
  let bound : ℝ := 4 * 16392 * momentConstant
  have hbound : 0 < bound := by dsimp [bound]; positivity
  refine ⟨max threshold 4, 2 * bound + 2, by positivity, by positivity, ?_⟩
  intro X Y hX hY
  have hY4 := (le_max_right threshold 4).trans hY
  have hYpos : 0 < Y := by linarith
  have hYlog : 0 < Real.log Y := Real.log_pos (by linarith)
  let scale := Y / Real.log Y
  have hscale : 1 ≤ scale := by
    dsimp [scale]
    exact (le_div_iff₀ hYlog).mpr (by linarith [Real.log_le_sub_one_of_pos hYpos])
  let k := (primesInBlock X Y).card
  change (k : ℝ) ≤ (2 * bound + 2) * scale
  by_cases hk : k < 2
  · have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk.le
    have hC : (2 : ℝ) ≤ 2 * bound + 2 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hscale)]
  · have hkNat : 1 ≤ k := by omega
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_not_gt hk
    let length := naturalBlockLength X Y
    let sieveScale := 16392 * Y / (Real.log Y)^2
    have hsieveScale : 0 ≤ sieveScale := by dsimp [sieveScale]; positivity
    have hsum :
        (∑ d ∈ Icc 1 length, ((coveredBySingleShift X Y (d : ℤ)).card : ℝ)) ≤
          sieveScale * (∑ d ∈ Icc 1 length, singularFactor d ^ 2) := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro d hd
      have hd0 : (d : ℤ) ≠ 0 := by
        exact_mod_cast (by have := (mem_Icc.mp hd).1; omega : d ≠ 0)
      have hs := sieve X Y hX ((le_max_left threshold 4).trans hY) d hd0
      rw [Int.natAbs_natCast] at hs
      refine hs.trans ?_
      have hS := one_le_singularFactor d
      have hSsq : singularFactor d ≤ singularFactor d ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hS) (singularFactor_pos d).le]
      calc
        _ = sieveScale * singularFactor d := by dsimp [sieveScale]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hSsq hsieveScale
    have hlength : (length : ℝ) ≤ 2 * Y := by
      linarith [(naturalBlockLength_bounds X Y hX hYpos.le).2]
    have hmoment :
        (∑ d ∈ Icc 1 length, singularFactor d ^ 2) ≤ 2 * Y * momentConstant :=
      (singular_moment_bounded_by_small_primes length 2 (by decide)).trans
        (mul_le_mul_of_nonneg_right hlength hmomentConstant.le)
    have hchoose : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
    have hcount := Nat.mul_le_mul_left 2 (choose_primeCount_le_sum_shiftCounts X Y)
    change 2 * k.choose 2 ≤ _ at hcount
    rw [hchoose] at hcount
    have hcountR := (Nat.cast_le (α := ℝ)).mpr hcount
    push_cast [Nat.cast_sub hkNat] at hcountR
    have hfactorial : (k : ℝ) * ((k : ℝ) - 1) ≤ bound * scale ^ 2 := calc
      _ ≤ 2 * ∑ d ∈ Icc 1 length, ((coveredBySingleShift X Y (d : ℤ)).card : ℝ) := hcountR
      _ ≤ 2 * (sieveScale * (2 * Y * momentConstant)) := by
        gcongr
        exact hsum.trans (mul_le_mul_of_nonneg_left hmoment hsieveScale)
      _ = _ := by dsimp [sieveScale, bound, scale]; ring
    have hfactors : (k : ℝ)^2 ≤ 2 * bound * scale^2 := by
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ k) (sub_nonneg.mpr hk')]
    have hC : 2 * bound ≤ (2 * bound + 2)^2 := by nlinarith [sq_nonneg (2 * bound)]
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ 2 * bound * scale^2 := hfactors
      _ ≤ (2 * bound + 2)^2 * scale^2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)
      _ = _ := by ring

end Goldbach
