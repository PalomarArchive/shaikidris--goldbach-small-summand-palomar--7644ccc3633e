module
public import Goldbach.PairSecondMoment
public import Goldbach.PairSievePrimeCount
public import Goldbach.Theorem1Assembly
@[expose] public section

/-!
# Uniform Goldbach second moment at the three-quarter block length

The even-block average keeps the representation scale given by the actual
number of small odd primes.
-/

namespace Goldbach

open Finset Filter

private theorem evenBlock_card_lower {X Y : ℝ} (hX : 0 ≤ X) (hY : 4 ≤ Y) :
    Y / 4 ≤ ((evenBlock X Y).card : ℝ) := by
  have hcard : ((Ioc (⌊X⌋₊ / 2) (⌊X + Y⌋₊ / 2)) : Finset ℕ).card =
      (evenBlock X Y).card := by
    refine card_bij (fun m _ => 2 * m) ?_ ?_ ?_
    · intro m hm
      obtain ⟨hleft, hright⟩ := mem_Ioc.mp hm
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ⟨m, by omega⟩⟩
    · intro p _ q _ heq
      omega
    · intro n hn
      obtain ⟨hnblock, ⟨m, hm⟩⟩ := mem_filter.mp hn
      obtain ⟨hleft, hright⟩ := mem_Ioc.mp hnblock
      exact ⟨m, mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hfloorL : (⌊X / 2⌋₊ : ℝ) ≤ X / 2 := Nat.floor_le (by positivity)
  have hfloorR := Nat.lt_floor_add_one ((X + Y) / 2)
  have hmono : ⌊X / 2⌋₊ ≤ ⌊(X + Y) / 2⌋₊ := Nat.floor_mono (by linarith)
  rw [← hcard, Nat.card_Ioc, ← Nat.floor_div_natCast X 2,
    ← Nat.floor_div_natCast (X + Y) 2]
  change Y / 4 ≤ ((⌊(X + Y) / 2⌋₊ - ⌊X / 2⌋₊ : ℕ) : ℝ)
  rw [Nat.cast_sub hmono]
  linarith

/-- For all large base points and uniformly in all sufficiently large
cutoffs through `(log X)^2`, the even-block second moment is bounded by a
constant times `μ + μ²`, with `μ = K_h / log X`. -/
theorem evenBlock_secondMoment_le :
    ∃ H C : ℝ, 0 < H ∧ 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ h : ℕ,
      H ≤ (h : ℝ) → (h : ℝ) ≤ (Real.log X)^2 →
      let Y := X ^ (3 / 4 : ℝ)
      let μ := ((oddPrimesUpTo h).card : ℝ) / Real.log X
      (∑ N ∈ evenBlock X Y, (smallGoldbachCount h N : ℝ)^2) /
        ((evenBlock X Y).card : ℝ) ≤ C * (μ + μ^2) := by
  obtain ⟨Tm, Cm, hTm, hCm, moment⟩ := sum_smallGoldbachCount_sq_le
  obtain ⟨Tp, Cp, hTp, hCp, primes⟩ := primeCount_realBlock_le
  obtain ⟨Hp, hHp⟩ := eventually_atTop.mp
    ((tendsto_order.1 tendsto_oddPrimesUpTo_card_div_pnt).1 (1/2) (by norm_num))
  let H := max Tm (max Hp 2 : ℕ)
  refine ⟨H, 4 * (4 * Cp + 32 * Cm), ?_, by positivity, ?_⟩
  · exact hTm.trans_le (le_max_left _ _)
  have hpow := tendsto_rpow_atTop (show (0 : ℝ) < 3/4 by norm_num)
  have hsmallY := (isLittleO_log_rpow_rpow_atTop (s := 3/4) 2 (by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  have hsmallX := (isLittleO_log_rpow_rpow_atTop (s := 1) 2 (by norm_num)).bound
    (show (0 : ℝ) < 1/2 by norm_num)
  filter_upwards [eventually_ge_atTop (10 : ℝ),
    hpow.eventually_ge_atTop (max (max Tm Tp) 4), hsmallY, hsmallX] with X hX hYlarge hYsmall hXsmall
  intro h hh hhlog
  let Y := X ^ (3/4 : ℝ)
  let Z := Y + (h : ℝ)
  let K : ℝ := (oddPrimesUpTo h).card
  let μ := K / Real.log X
  change (∑ N ∈ evenBlock X Y, (smallGoldbachCount h N : ℝ)^2) /
    ((evenBlock X Y).card : ℝ) ≤ 4 * (4 * Cp + 32 * Cm) * (μ + μ^2)
  have hXpos : 0 < X := by linarith
  have hXlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hY4 : 4 ≤ Y := (le_max_right _ _).trans hYlarge
  have hYpos : 0 < Y := by linarith
  have hYnonneg : 0 ≤ Y := hYpos.le
  have hlogPower : Real.log X ^ (2 : ℝ) = Real.log X ^ (2 : ℕ) :=
    Real.rpow_natCast (Real.log X) 2
  have hhY : (h : ℝ) ≤ Y := by
    apply hhlog.trans
    calc
      _ ≤ |(Real.log X)^2| := le_abs_self _
      _ ≤ |Y| := by simpa only [hlogPower, Real.norm_eq_abs, one_mul] using hYsmall
      _ = _ := abs_of_nonneg hYnonneg
  have hhX : (h : ℝ) + 4 < X := by
    have hcontrol : (Real.log X)^2 ≤ (1/2 : ℝ) * X := calc
      _ ≤ |(Real.log X)^2| := le_abs_self _
      _ ≤ (1/2 : ℝ) * |X| := by simpa only [hlogPower, Real.rpow_one, Real.norm_eq_abs] using hXsmall
      _ = _ := by rw [abs_of_nonneg hXpos.le]
    linarith
  have hZlower : Y ≤ Z := le_add_of_nonneg_right (Nat.cast_nonneg h)
  have hZupper : Z ≤ 2 * Y := by dsimp [Z]; linarith
  have hZlog : (Real.log X) / 2 ≤ Real.log Z := by
    have h := Real.log_le_log hYpos hZlower
    rw [show Real.log Y = (3/4 : ℝ) * Real.log X from Real.log_rpow hXpos _] at h
    linarith
  have hhNat : max Hp 2 ≤ h := by
    exact_mod_cast (show ((max Hp 2 : ℕ) : ℝ) ≤ (h : ℝ) from (le_max_right _ _).trans hh)
  have hhlogPos : 0 < Real.log (h : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < h by omega))
  have hhpos : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hsmallPrimeScale : (h : ℝ) / Real.log h ≤ 2 * K := by
    have hratio := hHp h ((le_max_left _ _).trans hhNat)
    change (1/2 : ℝ) < K / ((h : ℝ) / Real.log h) at hratio
    have hp := (lt_div_iff₀ (div_pos hhpos hhlogPos)).mp hratio
    linarith
  have hlargePrimeScale : Z / Real.log Z ≤ 4 * (Y / Real.log X) := calc
    _ ≤ (2 * Y) / (Real.log X / 2) :=
      (div_le_div_of_nonneg_right hZupper (by linarith)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hZlog)
    _ = _ := by field_simp <;> norm_num
  have hlargePairScale : Z / (Real.log Z)^2 ≤ 8 * (Y / (Real.log X)^2) := calc
    _ ≤ (2 * Y) / (Real.log X / 2)^2 :=
      (div_le_div_of_nonneg_right hZupper (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr))
    _ = _ := by field_simp <;> norm_num
  have hcardLarge := (primes (X - h) Z (by linarith)
    ((le_max_right _ _).trans ((le_max_left _ _).trans (hYlarge.trans hZlower)))).trans
      (mul_le_mul_of_nonneg_left hlargePrimeScale hCp.le)
  have hcardEven := evenBlock_card_lower hXpos.le hY4
  have hcardEvenPos : 0 < ((evenBlock X Y).card : ℝ) := by linarith
  have hraw := moment h X Y hhX ((le_max_left _ _).trans hh)
    ((le_max_left _ _).trans ((le_max_left _ _).trans (hYlarge.trans hZlower)))
  have hdiag : K * ((PrimeShifts.primesInBlock (X - h) Z).card : ℝ) ≤
      Y * (4 * Cp * μ) := by
    calc
      _ ≤ K * (Cp * (4 * (Y / Real.log X))) := mul_le_mul_of_nonneg_left hcardLarge (by dsimp [K]; positivity)
      _ = _ := by dsimp [μ]; ring
  have hsieve : Cm * ((h : ℝ) / Real.log h)^2 * (Z / (Real.log Z)^2) ≤
      Y * (32 * Cm * μ^2) := by
    calc
      _ ≤ Cm * (2 * K)^2 * (8 * (Y / (Real.log X)^2)) := by gcongr
      _ = _ := by dsimp [μ]; ring
  have hsum : (∑ N ∈ evenBlock X Y, (smallGoldbachCount h N : ℝ)^2) ≤
      Y * (4 * Cp * μ + 32 * Cm * μ^2) := by
    exact hraw.trans (by linarith [add_le_add hdiag hsieve])
  calc
    _ ≤ (Y * (4 * Cp * μ + 32 * Cm * μ^2)) / ((evenBlock X Y).card : ℝ) :=
      div_le_div_of_nonneg_right hsum hcardEvenPos.le
    _ ≤ (Y * (4 * Cp * μ + 32 * Cm * μ^2)) / (Y / 4) :=
      div_le_div_of_nonneg_left (by dsimp [μ, K]; positivity) (by positivity) hcardEven
    _ = 4 * (4 * Cp * μ + 32 * Cm * μ^2) := by field_simp
    _ ≤ _ := by
      have hμ : 0 ≤ μ := by dsimp [μ, K]; positivity
      nlinarith [mul_nonneg hCp.le (sq_nonneg μ), mul_nonneg hCm.le hμ]

end Goldbach
