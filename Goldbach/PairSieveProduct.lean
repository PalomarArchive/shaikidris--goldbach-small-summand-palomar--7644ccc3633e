module
public import Goldbach.Definitions
public import PrimeShifts.PrimePairRealBlocks
public import PrimeShifts.SingularMomentTail
@[expose] public section

/-!
# A product bound for two prime-pair counts

Two applications of the same real-block sieve leave the square of one
singular factor. Its average controls the entire sum over differences.
-/

namespace Goldbach

open Finset

private theorem blockPrimePairCount_eq_coveredBySingleShift (X Y : ℝ) (d : ℕ) :
    blockPrimePairCount X Y d = (PrimeShifts.coveredBySingleShift X Y (d : ℤ)).card := by
  unfold blockPrimePairCount
  congr 1
  ext q
  have hnonneg : (0 : ℤ) ≤ (q : ℤ) + (d : ℤ) := by positivity
  have htoNat : ((q : ℤ) + (d : ℤ)).toNat = q + d := by
    rw [← Int.natCast_add, Int.toNat_natCast]
  simp [PrimeShifts.coveredBySingleShift, PrimeShifts.primesInBlock, intBlock,
    htoNat, hnonneg, and_assoc]

private theorem smallPrimePairCount_le_blockPrimePairCount (h d : ℕ) :
    smallPrimePairCount h d ≤ blockPrimePairCount 0 h d := by
  unfold smallPrimePairCount blockPrimePairCount
  apply card_le_card
  intro p hp
  obtain ⟨hpSmall, hpShift⟩ := mem_filter.mp hp
  obtain ⟨hpBounds, hpPrime⟩ := mem_filter.mp hpSmall
  have hpRange := mem_Icc.mp hpBounds
  have hpShiftPrime := (mem_filter.mp hpShift).2
  simpa [intBlock, show 0 < p by omega, hpRange.2, hpPrime] using hpShiftPrime

/-- The total product of pair counts over positive differences up to `h` is
uniformly bounded in the starting point of the large block. Only its length
and the small cutoff enter the scale. -/
theorem sum_primePairProducts_le :
    ∃ T C : ℝ, 0 < T ∧ 0 < C ∧ ∀ (h : ℕ) (X Y : ℝ),
      0 ≤ X → T ≤ (h : ℝ) → T ≤ Y →
      (∑ d ∈ Icc 1 h, (smallPrimePairCount h d : ℝ) * blockPrimePairCount X Y d) ≤
        C * ((h : ℝ) / Real.log h)^2 * (Y / (Real.log Y)^2) := by
  obtain ⟨threshold, sieve⟩ := PrimeShifts.real_blocks_all_integer_shifts
  let momentConstant :=
    (PrimeShifts.singularFactor (_root_.primorial 3))^2 * Real.exp 8
  have hmomentConstant : 0 < momentConstant :=
    mul_pos (sq_pos_of_pos (PrimeShifts.singularFactor_pos _)) (Real.exp_pos _)
  refine ⟨max threshold 2, 16392^2 * momentConstant, by positivity, by positivity, ?_⟩
  intro h X Y hX hh hY
  have hYnonneg : 0 ≤ Y := by linarith [(le_max_right threshold 2).trans hY]
  let scale := (16392 : ℝ)^2 * ((h : ℝ) / (Real.log h)^2) * (Y / (Real.log Y)^2)
  have hscale : 0 ≤ scale := by dsimp [scale]; positivity
  have hbound : ∀ d ∈ Icc 1 h,
      (smallPrimePairCount h d : ℝ) * blockPrimePairCount X Y d ≤
        scale * PrimeShifts.singularFactor d ^ 2 := by
    intro d hd
    have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast (by have := (mem_Icc.mp hd).1; omega : d ≠ 0)
    have hsmall := sieve 0 h le_rfl ((le_max_left threshold 2).trans hh) d hd0
    have hlarge := sieve X Y hX ((le_max_left threshold 2).trans hY) d hd0
    simp only [Int.natAbs_natCast, ← blockPrimePairCount_eq_coveredBySingleShift] at hsmall hlarge
    have hsmall' : (smallPrimePairCount h d : ℝ) ≤
        16392 * PrimeShifts.singularFactor d * h / (Real.log h)^2 := by
      exact (Nat.cast_le.mpr (smallPrimePairCount_le_blockPrimePairCount h d)).trans hsmall
    have hfactor := PrimeShifts.singularFactor_pos d
    convert mul_le_mul hsmall' hlarge (by positivity) (by positivity) using 1
    dsimp [scale]
    ring
  have hmoment : (∑ d ∈ Icc 1 h, PrimeShifts.singularFactor d ^ 2) ≤ (h : ℝ) * momentConstant :=
    PrimeShifts.singular_moment_bounded_by_small_primes h 2 (by decide)
  calc
    _ ≤ ∑ d ∈ Icc 1 h, scale * PrimeShifts.singularFactor d ^ 2 := sum_le_sum hbound
    _ = scale * ∑ d ∈ Icc 1 h, PrimeShifts.singularFactor d ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ scale * ((h : ℝ) * momentConstant) := mul_le_mul_of_nonneg_left hmoment hscale
    _ = _ := by dsimp [scale]; ring

/-- A square-mass bound for the single small-prime gap count. -/
theorem sum_smallPrimePairCount_sq_le :
    ∃ T C : ℝ, 0 < T ∧ 0 < C ∧ ∀ h : ℕ, T ≤ (h : ℝ) →
      (∑ d ∈ Icc 1 h, (smallPrimePairCount h d : ℝ)^2) ≤
        C * ((h : ℝ) / Real.log h)^4 / h := by
  obtain ⟨T, C, hT, hC, hb⟩ := sum_primePairProducts_le
  refine ⟨max T 2, C, by positivity, hC, ?_⟩
  intro h hh
  have hh2 : (2 : ℝ) ≤ h := (le_max_right T 2).trans hh
  have hhpos : 0 < (h : ℝ) := by linarith
  have hlog : 0 < Real.log (h : ℝ) := Real.log_pos (by linarith)
  calc
    _ ≤ ∑ d ∈ Icc 1 h, (smallPrimePairCount h d : ℝ) * blockPrimePairCount 0 h d := by
      apply sum_le_sum
      intro d _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (smallPrimePairCount_le_blockPrimePairCount h d)) (Nat.cast_nonneg _)
    _ ≤ C * ((h : ℝ) / Real.log h)^2 * ((h : ℝ) / (Real.log h)^2) :=
      hb h 0 h le_rfl ((le_max_left T 2).trans hh) ((le_max_left T 2).trans hh)
    _ = _ := by field_simp

end Goldbach
