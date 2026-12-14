module
public import Goldbach.PairFirstMoment
public import Goldbach.PairNormalizedMoment
@[expose] public section

/-!
# Positive represented proportion from lower prime supply

The finite first moment and the even-block second moment meet at the same
cutoff and the same averaged representation count.
-/

namespace Goldbach

open Finset Filter

private theorem firstMoment_sq_le_hitCount_mul_secondMoment (X Y : ℝ) (h : ℕ) :
    (∑ N ∈ evenBlock X Y, (smallGoldbachCount h N : ℝ))^2 ≤
      (((evenBlock X Y).filter (fun N => 0 < smallGoldbachCount h N)).card : ℝ) *
        ∑ N ∈ evenBlock X Y, (smallGoldbachCount h N : ℝ)^2 := by
  let hits := (evenBlock X Y).filter (fun N => 0 < smallGoldbachCount h N)
  have hsum : (∑ N ∈ hits, (smallGoldbachCount h N : ℝ)) =
      ∑ N ∈ evenBlock X Y, (smallGoldbachCount h N : ℝ) := by
    dsimp only [hits]
    rw [sum_filter]
    apply sum_congr rfl
    intro N _
    split_ifs with hN
    · rfl
    · simp [Nat.eq_zero_of_not_pos hN]
  have hcauchy := sum_mul_sq_le_sq_mul_sq hits (fun _ => (1 : ℝ))
    (fun N => (smallGoldbachCount h N : ℝ))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hsum] at hcauchy
  have hsecond := sum_le_sum_of_subset_of_nonneg (filter_subset (fun N =>
    0 < smallGoldbachCount h N) (evenBlock X Y)) (fun N _ _ =>
    sq_nonneg (smallGoldbachCount h N : ℝ))
  exact hcauchy.trans (mul_le_mul_of_nonneg_left hsecond (by positivity))

/-- A lower bound for the interior prime supply and an upper bound for the
normalized second moment give a quantitative lower represented fraction. -/
theorem representedFraction_ge_of_interiorPrimeSupply (X Y : ℝ) (h : ℕ)
    (hX : 2 ≤ X) (hhX : (h : ℝ) ≤ X) (hhY : (h : ℝ) ≤ Y)
    (hEven : 0 < (evenBlock X Y).card) (a C : ℝ) (ha : 0 < a) (hC : 0 < C)
    (lowerInteriorPrimeSupply :
      a * (((evenBlock X Y).card : ℝ) / Real.log X) ≤
        ((PrimeShifts.primesInBlock X (Y - h)).card : ℝ))
    (positiveScale : 0 < ((oddPrimesUpTo h).card : ℝ) / Real.log X)
    (normalizedSecondMoment :
      let μ := ((oddPrimesUpTo h).card : ℝ) / Real.log X
      (∑ N ∈ evenBlock X Y, (smallGoldbachCount h N : ℝ)^2) /
        ((evenBlock X Y).card : ℝ) ≤ C * (μ + μ^2)) :
    let μ := ((oddPrimesUpTo h).card : ℝ) / Real.log X
    (a^2 * μ) / (C * (1 + μ)) ≤
      (((evenBlock X Y).filter (fun N => 0 < smallGoldbachCount h N)).card : ℝ) /
        ((evenBlock X Y).card : ℝ) := by
  let μ := ((oddPrimesUpTo h).card : ℝ) / Real.log X
  let E : ℝ := (evenBlock X Y).card
  let R : ℝ := ((evenBlock X Y).filter (fun N => 0 < smallGoldbachCount h N)).card
  let S := ∑ N ∈ evenBlock X Y, (smallGoldbachCount h N : ℝ)
  let Q := ∑ N ∈ evenBlock X Y, (smallGoldbachCount h N : ℝ)^2
  change (a^2 * μ) / (C * (1 + μ)) ≤ R / E
  change Q / E ≤ C * (μ + μ^2) at normalizedSecondMoment
  have hE : 0 < E := Nat.cast_pos.mpr hEven
  have hμ : 0 < μ := positiveScale
  have hfinite :
      ((oddPrimesUpTo h).card : ℝ) * ((PrimeShifts.primesInBlock X (Y - h)).card : ℝ) ≤ S := by
    dsimp only [S]
    exact_mod_cast (smallGoldbachCount_firstMoment_sandwich X Y h hX hhX hhY).1
  have hfirst : a * μ ≤ S / E := by
    apply (le_div_iff₀ hE).2
    calc
      _ = ((oddPrimesUpTo h).card : ℝ) * (a * (E / Real.log X)) := by dsimp [μ]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left lowerInteriorPrimeSupply (by positivity)).trans hfinite
  have hcauchy : (S / E)^2 ≤ (R / E) * (Q / E) := calc
    _ = S^2 / E^2 := by ring
    _ ≤ (R * Q) / E^2 :=
      div_le_div_of_nonneg_right (firstMoment_sq_le_hitCount_mul_secondMoment X Y h) (sq_nonneg _)
    _ = _ := by ring
  have hsq : (a * μ)^2 ≤ (S / E)^2 := by gcongr
  have hfraction : 0 ≤ R / E := by dsimp [R]; positivity
  have hscaled := hsq.trans (hcauchy.trans
    (mul_le_mul_of_nonneg_left normalizedSecondMoment hfraction))
  apply (div_le_iff₀ (mul_pos hC (by linarith))).2
  refine le_of_mul_le_mul_right ?_ hμ
  calc
    _ = (a * μ)^2 := by ring
    _ ≤ _ := hscaled
    _ = _ := by ring

/-- A positive lower prime supply in the first half of the three-quarter
block gives a positive represented fraction, uniformly at cutoffs in the
PAIR range whose mean scale is at least `m > 0`. -/
theorem eventually_representedFraction_pos_of_halfBlockPrimeSupply
    (a m : ℝ) (ha : 0 < a) (hm : 0 < m)
    (halfBlockPrimeSupply : ∀ᶠ X : ℝ in atTop,
      let Y := X ^ (3 / 4 : ℝ)
      a * (Y / Real.log X) ≤ ((PrimeShifts.primesInBlock X (Y / 2)).card : ℝ)) :
    ∃ H c : ℝ, 0 < H ∧ 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∀ h : ℕ,
      H ≤ (h : ℝ) → (h : ℝ) ≤ Real.log X ^ 2 →
      m ≤ ((oddPrimesUpTo h).card : ℝ) / Real.log X →
      let Y := X ^ (3 / 4 : ℝ)
      c ≤ (((evenBlock X Y).filter (fun N => 0 < smallGoldbachCount h N)).card : ℝ) /
        ((evenBlock X Y).card : ℝ) := by
  obtain ⟨H, C, hH, hC, hmoment⟩ := evenBlock_secondMoment_le
  have hcontrol := (isLittleO_log_rpow_rpow_atTop (s := 3/4) 2 (by norm_num)).bound
    (show (0 : ℝ) < 1/2 by norm_num)
  have hlarge := (tendsto_rpow_atTop (show (0 : ℝ) < 3/4 by norm_num)).eventually_ge_atTop 4
  refine ⟨H, ((a / 2)^2 * m) / (C * (1 + m)), hH, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), hlarge, hcontrol, halfBlockPrimeSupply, hmoment]
    with X hX hY4 hcutoff hSupply hMoment
  intro h hh hhlog hmin
  let Y := X ^ (3/4 : ℝ)
  let μ := ((oddPrimesUpTo h).card : ℝ) / Real.log X
  have hX0 : 0 ≤ X := by linarith
  have hXlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hY0 : 0 ≤ Y := by linarith
  have hlogPower : Real.log X ^ (2 : ℝ) = Real.log X ^ (2 : ℕ) := Real.rpow_natCast _ 2
  have hhYhalf : (h : ℝ) ≤ Y / 2 := calc
    _ ≤ (Real.log X)^2 := hhlog
    _ ≤ |(Real.log X)^2| := le_abs_self _
    _ ≤ (1/2 : ℝ) * |Y| := by simpa only [hlogPower, Real.norm_eq_abs] using hcutoff
    _ = _ := by rw [abs_of_nonneg hY0]; ring
  have hhY : (h : ℝ) ≤ Y := by linarith
  have hYleX : Y ≤ X := by
    calc
      Y ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = X := Real.rpow_one X
  have hblock : ((evenBlock X Y).card : ℝ) ≤ 2 * Y := by
    have hsub : (evenBlock X Y).card ≤ PrimeShifts.naturalBlockLength X Y := by
      have hs : (evenBlock X Y).card ≤ (intBlock X Y).card :=
        card_le_card (filter_subset _ _)
      simpa only [intBlock, Nat.card_Ioc, PrimeShifts.naturalBlockLength] using hs
    have hs : ((evenBlock X Y).card : ℝ) ≤ (PrimeShifts.naturalBlockLength X Y : ℝ) := by
      exact_mod_cast hsub
    linarith [(PrimeShifts.naturalBlockLength_bounds X Y hX0 hY0).2]
  have hEven : 0 < (evenBlock X Y).card := by
    have hfloor : ⌊X⌋₊ + 2 ≤ ⌊X + Y⌋₊ := by
      apply Nat.le_floor
      push_cast
      linarith [Nat.floor_le hX0]
    apply card_pos.mpr
    refine ⟨2 * (⌊X⌋₊ / 2 + 1), mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩⟩
    exact ⟨⌊X⌋₊ / 2 + 1, by omega⟩
  have hsubset : PrimeShifts.primesInBlock X (Y / 2) ⊆ PrimeShifts.primesInBlock X (Y - h) := by
    intro q hq
    obtain ⟨hqBlock, hqPrime⟩ := mem_filter.mp hq
    obtain ⟨hqLeft, hqRight⟩ := mem_Ioc.mp hqBlock
    exact mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨hqLeft, hqRight.trans (Nat.floor_mono (by linarith))⟩, hqPrime⟩
  have hInterior : (a / 2) * (((evenBlock X Y).card : ℝ) / Real.log X) ≤
      ((PrimeShifts.primesInBlock X (Y - h)).card : ℝ) := calc
    _ ≤ (a / 2) * ((2 * Y) / Real.log X) := by gcongr
    _ = a * (Y / Real.log X) := by ring
    _ ≤ _ := hSupply.trans (by exact_mod_cast card_le_card hsubset)
  have hμ : 0 < μ := hm.trans_le hmin
  have hfrac := representedFraction_ge_of_interiorPrimeSupply X Y h hX (hhY.trans hYleX)
    hhY hEven (a / 2) C (by positivity) hC hInterior hμ (hMoment h hh hhlog)
  have hratio : m / (1 + m) ≤ μ / (1 + μ) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).2 (by nlinarith)
  calc
    _ = ((a / 2)^2 / C) * (m / (1 + m)) := by field_simp
    _ ≤ ((a / 2)^2 / C) * (μ / (1 + μ)) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = ((a / 2)^2 * μ) / (C * (1 + μ)) := by field_simp
    _ ≤ _ := hfrac

end Goldbach
