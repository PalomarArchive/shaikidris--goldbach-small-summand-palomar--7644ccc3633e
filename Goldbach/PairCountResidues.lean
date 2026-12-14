module
public import Goldbach.PairMajorantClassMeans
public import Goldbach.PairPositiveMajorant
public import Mathlib.Data.Finset.Sigma
@[expose] public section

/-!
# Fixed-class first moments of the actual Goldbach count

A finite residue convolution describes the class mass up to the
endpoint pairs lost or gained by translating the large-prime block.
-/

namespace Goldbach

open Finset Filter
open scoped Topology

/-- The large primes in one residue class of the prescribed block. -/
noncomputable def blockPrimeResidue (X Y : ℝ) (M a : ℕ) : Finset ℕ :=
  (PrimeShifts.primesInBlock X Y).filter (fun q => q % M = a)

/-- The small odd primes in one residue class. -/
def smallPrimeResidue (h M a : ℕ) : Finset ℕ :=
  (oddPrimesUpTo h).filter (fun p => p % M = a)

private def translatedPrimeResidue (L U p M a : ℕ) : Finset ℕ :=
  (Ioc (L - p) (U - p)).filter (fun q => q.Prime ∧ (p + q) % M = a)

private theorem classCount_eq_sum_translated (X Y : ℝ) (h M a : ℕ)
    (hX : (h : ℝ) + 2 ≤ X) (hY : 0 ≤ Y) :
    ∑ N ∈ (evenBlock X Y).filter (fun N => N % M = a), smallGoldbachCount h N =
      ∑ p ∈ oddPrimesUpTo h, (translatedPrimeResidue ⌊X⌋₊ ⌊X + Y⌋₊ p M a).card := by
  let E := (evenBlock X Y).filter (fun N => N % M = a)
  let small := oddPrimesUpTo h
  let reps := fun N : ℕ => small.filter (fun p => p ≤ N ∧ (N - p).Prime)
  let L := ⌊X⌋₊
  let U := ⌊X + Y⌋₊
  have hL : h + 2 ≤ L := Nat.le_floor (by exact_mod_cast hX)
  have hU : L ≤ U := Nat.floor_mono (by linarith)
  have hpBound (p : ℕ) (hp : p ∈ small) : p ≤ h := (mem_Icc.mp (mem_filter.mp hp).1).2
  have hcount : (E.sigma reps).card =
      (small.sigma (fun p => translatedPrimeResidue L U p M a)).card := by
    apply card_nbij' (fun b : Σ _ : ℕ, ℕ => (⟨b.2, b.1 - b.2⟩ : Σ _ : ℕ, ℕ))
      (fun b : Σ _ : ℕ, ℕ => ⟨b.1 + b.2, b.1⟩)
    · rintro ⟨N, p⟩ hNp
      obtain ⟨hN, hp⟩ := mem_sigma.mp hNp
      obtain ⟨hEven, hclass⟩ := mem_filter.mp hN
      obtain ⟨hBlock, _⟩ := mem_filter.mp hEven
      obtain ⟨hnlo, hnhi⟩ := mem_Ioc.mp hBlock
      obtain ⟨hpSmall, hpN, hpPrime⟩ := mem_filter.mp hp
      change L < N at hnlo
      change N ≤ U at hnhi
      change N % M = a at hclass
      change p ≤ N at hpN
      have hph := hpBound p hpSmall
      apply mem_sigma.mpr
      change p ∈ small ∧ N - p ∈ translatedPrimeResidue L U p M a
      exact ⟨hpSmall, mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hpPrime, by rwa [Nat.add_sub_of_le hpN]⟩⟩
    · rintro ⟨p, q⟩ hpq
      obtain ⟨hp, hq⟩ := mem_sigma.mp hpq
      obtain ⟨hqRange, hqPrime, hqClass⟩ := mem_filter.mp hq
      obtain ⟨hqlo, hqhi⟩ := mem_Ioc.mp hqRange
      obtain ⟨hpRange, hpPrime⟩ := mem_filter.mp hp
      have hp3 := (mem_Icc.mp hpRange).1
      have hph := hpBound p hp
      change 3 ≤ p at hp3
      change L - p < q at hqlo
      change q ≤ U - p at hqhi
      change p.Prime at hpPrime
      change q.Prime at hqPrime
      have hpOdd : Odd p := hpPrime.odd_of_ne_two (by omega)
      have hqOdd : Odd q := hqPrime.odd_of_ne_two (by omega)
      have hsum : L < p + q ∧ p + q ≤ U := ⟨by omega, by omega⟩
      apply mem_sigma.mpr
      change p + q ∈ E ∧ p ∈ reps (p + q)
      exact ⟨mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_Ioc.mpr hsum, hpOdd.add_odd hqOdd⟩, hqClass⟩,
        mem_filter.mpr ⟨hp, by omega, by rwa [Nat.add_sub_cancel_left]⟩⟩
    · rintro ⟨N, p⟩ hNp
      have hpN := (mem_filter.mp (mem_sigma.mp hNp).2).2.1
      change p ≤ N at hpN
      change (⟨p + (N - p), p⟩ : Σ _ : ℕ, ℕ) = ⟨N, p⟩
      rw [Nat.add_sub_of_le hpN]
    · rintro ⟨p, q⟩ _
      change (⟨p, p + q - p⟩ : Σ _ : ℕ, ℕ) = ⟨p, q⟩
      rw [Nat.add_sub_cancel_left]
  simpa only [card_sigma, E, reps, small, L, U, smallGoldbachCount] using hcount

/-- Translating both ends of an integer block by `p` changes the
count of any fixed predicate by at most `p`. -/
theorem filteredIoc_card_sub_le_of_translate (L U p : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    |(((Ioc (L - p) (U - p)).filter P).card : ℝ) -
      (((Ioc L U).filter P).card : ℝ)| ≤ p := by
  let A := (Ioc (L - p) (U - p)).filter P
  let B := (Ioc L U).filter P
  have hAB : A \ B ⊆ Ioc (L - p) L := by
    intro q hq
    obtain ⟨hA, hB⟩ := mem_sdiff.mp hq
    obtain ⟨hRange, hPrime⟩ := mem_filter.mp hA
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hRange
    exact mem_Ioc.mpr ⟨hl, le_of_not_gt fun h =>
      hB (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h, hu.trans (Nat.sub_le _ _)⟩, hPrime⟩)⟩
  have hBA : B \ A ⊆ Ioc (U - p) U := by
    intro q hq
    obtain ⟨hB, hA⟩ := mem_sdiff.mp hq
    obtain ⟨hRange, hPrime⟩ := mem_filter.mp hB
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hRange
    exact mem_Ioc.mpr ⟨lt_of_not_ge fun h =>
      hA (mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.sub_le _ _).trans_lt hl, h⟩, hPrime⟩), hu⟩
  have h₁ : (A \ B).card ≤ p := (card_le_card hAB).trans (by rw [Nat.card_Ioc]; omega)
  have h₂ : (B \ A).card ≤ p := (card_le_card hBA).trans (by rw [Nat.card_Ioc]; omega)
  have he₁ := card_sdiff_add_card_inter A B
  have he₂ := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at he₂
  have hu : A.card ≤ B.card + p := by omega
  have hl : B.card ≤ A.card + p := by omega
  have hu' : (A.card : ℝ) ≤ (B.card : ℝ) + p := by exact_mod_cast hu
  have hl' : (B.card : ℝ) ≤ (A.card : ℝ) + p := by exact_mod_cast hl
  change |(A.card : ℝ) - (B.card : ℝ)| ≤ p
  rw [abs_le]
  constructor <;> linarith

/-- The absolute class-count error after translating the large primes
back to the unshifted block is at most the cutoff times the small-prime count. -/
theorem smallGoldbachCount_classMoment_boundary (X Y : ℝ) (h M a : ℕ)
    (hX : (h : ℝ) + 2 ≤ X) (hY : 0 ≤ Y) :
    |(∑ N ∈ (evenBlock X Y).filter (fun N => N % M = a), (smallGoldbachCount h N : ℝ)) -
      (∑ p ∈ oddPrimesUpTo h,
        (((PrimeShifts.primesInBlock X Y).filter (fun q => (p + q) % M = a)).card : ℝ))| ≤
        (h : ℝ) * ((oddPrimesUpTo h).card : ℝ) := by
  have hm :
      (∑ N ∈ (evenBlock X Y).filter (fun N => N % M = a), (smallGoldbachCount h N : ℝ)) =
        ∑ p ∈ oddPrimesUpTo h, ((translatedPrimeResidue ⌊X⌋₊ ⌊X + Y⌋₊ p M a).card : ℝ) := by
    exact_mod_cast (classCount_eq_sum_translated X Y h M a hX hY)
  rw [hm, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ oddPrimesUpTo h, (h : ℝ) := by
      apply sum_le_sum
      intro p hp
      have hpH := (mem_Icc.mp (mem_filter.mp hp).1).2
      refine le_trans ?_ (Nat.cast_le.mpr hpH)
      rw [PrimeShifts.primesInBlock, filter_filter]
      exact filteredIoc_card_sub_le_of_translate ⌊X⌋₊ ⌊X + Y⌋₊ p
        (fun q => q.Prime ∧ (p + q) % M = a)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]


/-- Solve a two-summand residue condition for the second summand. -/
theorem add_mod_eq_iff_complement (M a p q : ℕ) (hM : 0 < M) (ha : a < M) :
    (p + q) % M = a ↔ q % M = (a + M - p % M) % M := by
  let b := p % M
  have hb : b < M := Nat.mod_lt _ hM
  have hchange := (Nat.mod_modEq p M).add_right q
  change (b + q) % M = (p + q) % M at hchange
  rw [← hchange]
  calc
    (b + q) % M = a ↔ b + q ≡ a [MOD M] := by
      simp only [Nat.ModEq, Nat.mod_eq_of_lt ha]
    _ ↔ q ≡ a + M - b [MOD M] := ?_
  have hb' : b + (a + M - b) ≡ a [MOD M] := by
    change (b + (a + M - b)) % M = a % M
    rw [show b + (a + M - b) = a + M by omega, Nat.add_mod_right]
  exact ⟨fun h => Nat.ModEq.add_left_cancel' b (h.trans hb'.symm),
    fun h => (h.add_left b).trans hb'⟩

private theorem classConvolution_count (X Y : ℝ) (h M a : ℕ) (hM : 0 < M) (ha : a < M) :
    (∑ p ∈ oddPrimesUpTo h,
      (((PrimeShifts.primesInBlock X Y).filter (fun q => (p + q) % M = a)).card : ℝ)) =
      ∑ b ∈ range M, ((smallPrimeResidue h M b).card : ℝ) *
        ((blockPrimeResidue X Y M ((a + M - b) % M)).card : ℝ) := by
  have hres : ∀ p ∈ oddPrimesUpTo h, p % M ∈ range M :=
    fun p _ => mem_range.mpr (Nat.mod_lt p hM)
  rw [← sum_fiberwise_of_maps_to hres (fun p =>
    (((PrimeShifts.primesInBlock X Y).filter (fun q => (p + q) % M = a)).card : ℝ))]
  apply sum_congr rfl
  intro b _
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro p hp
  have hpRes := (mem_filter.mp hp).2
  apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
  unfold blockPrimeResidue
  apply filter_congr
  intro q _
  rw [add_mod_eq_iff_complement M a p q hM ha, hpRes]

/-- The normalized class mass differs from the two prime residue
frequencies convolved together by at most `h log X / Y`. -/
theorem normalizedSmallGoldbachCount_classMoment_boundary (X Y : ℝ) (h M a : ℕ)
    (hX : (h : ℝ) + 2 ≤ X) (hY : 0 < Y) (hh : 3 ≤ h) (hM : 0 < M) (ha : a < M) :
    |(1 / Y) * (∑ N ∈ (evenBlock X Y).filter (fun N => N % M = a),
      normalizedSmallGoldbachCount X h N) -
      ∑ b ∈ range M,
        (((smallPrimeResidue h M b).card : ℝ) / ((oddPrimesUpTo h).card : ℝ)) *
          ((Real.log X / Y) * ((blockPrimeResidue X Y M ((a + M - b) % M)).card : ℝ))| ≤
      (h : ℝ) * Real.log X / Y := by
  let K : ℝ := (oddPrimesUpTo h).card
  let scale := Real.log X / (Y * K)
  have hK : 0 < K := Nat.cast_pos.mpr (card_pos.mpr ⟨3, mem_filter.mpr
    ⟨mem_Icc.mpr ⟨le_rfl, hh⟩, Nat.prime_three⟩⟩)
  have hL : 0 ≤ Real.log X := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ h from Nat.cast_nonneg h])
  have hscale : 0 ≤ scale := div_nonneg hL (by positivity)
  have hboundary := smallGoldbachCount_classMoment_boundary X Y h M a hX hY.le
  rw [classConvolution_count X Y h M a hM ha] at hboundary
  have hmain :
      (∑ b ∈ range M,
        (((smallPrimeResidue h M b).card : ℝ) / K) *
          ((Real.log X / Y) * ((blockPrimeResidue X Y M ((a + M - b) % M)).card : ℝ))) =
        scale * ∑ b ∈ range M, ((smallPrimeResidue h M b).card : ℝ) *
          ((blockPrimeResidue X Y M ((a + M - b) % M)).card : ℝ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    dsimp only [scale]
    field_simp
  rw [hmain]
  simp only [normalizedSmallGoldbachCount, ← mul_sum, ← mul_assoc]
  change |(1 / Y * (Real.log X / K)) * _ - scale * _| ≤ _
  rw [show 1 / Y * (Real.log X / K) = scale by dsimp only [scale]; field_simp,
    ← mul_sub, abs_mul, abs_of_nonneg hscale]
  refine (mul_le_mul_of_nonneg_left hboundary hscale).trans_eq ?_
  dsimp only [scale]
  change Real.log X / (Y * K) * ((h : ℝ) * K) = _
  field_simp


/-- The normalized mass of a prime residue class. -/
noncomputable def reducedClassMass (M a : ℕ) : ℝ :=
  if a.Coprime M then 1 / (Nat.totient M : ℝ) else 0

/-- The proportions of small odd primes in each fixed primorial class. -/
def SmallPrimeResidueFrequencies (h : ℝ → ℕ) : Prop :=
  ∀ w : ℕ, 3 ≤ w → ∀ b ∈ range (primorial w),
    Tendsto (fun X : ℝ => ((smallPrimeResidue (h X) (primorial w) b).card : ℝ) /
      ((oddPrimesUpTo (h X)).card : ℝ)) atTop (𝓝 (reducedClassMass (primorial w) b))

/-- The prime-number-theorem normalization in each fixed primorial class
of the prescribed block. -/
def BlockPrimeResidueFrequencies (θ : ℝ) : Prop :=
  ∀ w : ℕ, 3 ≤ w → ∀ b ∈ range (primorial w),
    Tendsto (fun X : ℝ => (Real.log X / X ^ θ) *
      ((blockPrimeResidue X (X ^ θ) (primorial w) b).card : ℝ))
      atTop (𝓝 (reducedClassMass (primorial w) b))

/-- The two prime residue densities convolve to the normalized primorial profile. -/
theorem convolution_reducedClassMass (w a : ℕ) :
    (∑ b ∈ range (primorial w), reducedClassMass (primorial w) b *
      reducedClassMass (primorial w) ((a + primorial w - b) % primorial w)) =
      primorialApprox w a / (primorial w : ℝ) := by
  let M := primorial w
  have hM : 0 < M := primorial_pos w
  have hMne : (M : ℝ) ≠ 0 := by positivity
  have hgcd (x : ℕ) : (x % M).Coprime M ↔ x.Coprime M := by
    simp only [Nat.coprime_iff_gcd_eq_one]
    rw [Nat.gcd_comm (x % M) M, Nat.gcd_rec, Nat.mod_mod,
      ← Nat.gcd_rec M x, Nat.gcd_comm M x]
  calc
    _ = ∑ b ∈ range M, if b.Coprime M ∧ (a + M - b).Coprime M then
          1 / (Nat.totient M : ℝ)^2 else 0 := by
      apply sum_congr rfl
      intro b _
      change reducedClassMass M b * reducedClassMass M ((a + M - b) % M) = _
      simp only [reducedClassMass, hgcd]
      by_cases hb : b.Coprime M
      · by_cases hd : (a + M - b).Coprime M
        · rw [if_pos hb, if_pos hd, if_pos ⟨hb, hd⟩, ← one_div_pow, pow_two]
        · rw [if_neg hd, mul_zero, if_neg (fun h => hd h.2)]
      · rw [if_neg hb, zero_mul, if_neg (fun h => hb h.1)]
    _ = _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      unfold primorialApprox
      change _ = ((M : ℝ) / (Nat.totient M : ℝ)^2) *
        (((range M).filter (fun b => b.Coprime M ∧ (a + M - b).Coprime M)).card : ℝ) / (M : ℝ)
      have hφ : (Nat.totient M : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr hM).ne'
      field_simp

private theorem log_pow_div_power_tendsto_zero {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    Tendsto (fun X : ℝ => Real.log X ^ k / X ^ θ) atTop (𝓝 0) := by
  simpa only [Real.rpow_natCast] using
    (isLittleO_log_rpow_rpow_atTop (s := θ) (k : ℝ) hθ).tendsto_div_nhds_zero

/-- Fixed-class means of the actual Goldbach count follow from the two
separate prime residue distributions and the logarithmic cutoff cap. -/
theorem prescribedBlockClassMeans_of_primeResidueFrequencies {θ : ℝ}
    (hθ : 0 < θ) (h : ℝ → ℕ)
    (hh : ∀ᶠ X : ℝ in atTop, 3 ≤ h X)
    (hcap : ∀ᶠ X : ℝ in atTop, (h X : ℝ) ≤ (Real.log X)^2)
    (hsmall : SmallPrimeResidueFrequencies h) (hbig : BlockPrimeResidueFrequencies θ) :
    PrescribedBlockClassMeans θ (fun X => normalizedSmallGoldbachCount X (h X)) := by
  intro w hw a ha
  let M := primorial w
  have hM : 0 < M := primorial_pos w
  let conv := fun X : ℝ => ∑ b ∈ range M,
    (((smallPrimeResidue (h X) M b).card : ℝ) / ((oddPrimesUpTo (h X)).card : ℝ)) *
      ((Real.log X / X ^ θ) * ((blockPrimeResidue X (X ^ θ) M ((a + M - b) % M)).card : ℝ))
  have hconv : Tendsto conv atTop (𝓝 (primorialApprox w a / (M : ℝ))) := by
    have hlim := tendsto_finsetSum (range M) (fun b hb =>
      (hsmall w hw b hb).mul (hbig w hw ((a + M - b) % M)
        (mem_range.mpr (Nat.mod_lt _ hM))))
    simpa only [conv, M, convolution_reducedClassMass] using hlim
  have hshort := (log_pow_div_power_tendsto_zero (θ := 1) (by norm_num) 2).eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  have htail := log_pow_div_power_tendsto_zero hθ 3
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hεhalf : 0 < ε / 2 := by positivity
  filter_upwards [hh, hcap, hshort, htail.eventually (Iio_mem_nhds hεhalf),
    (Metric.tendsto_nhds.mp hconv) (ε / 2) hεhalf, eventually_ge_atTop (4 : ℝ)]
    with X hH hcapX hlogX htailX hconvX hX
  have hXpos : 0 < X := by linarith
  have hY : 0 < X ^ θ := Real.rpow_pos_of_pos hXpos _
  have hLog : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hlogSmall : Real.log X ^ 2 < (1 / 2 : ℝ) * X := by
    apply (div_lt_iff₀ hXpos).mp
    simpa only [Real.rpow_one] using hlogX
  have hhX : (h X : ℝ) + 2 ≤ X := by linarith
  have hB := normalizedSmallGoldbachCount_classMoment_boundary X (X ^ θ) (h X) M a
    hhX hY hH hM (mem_range.mp ha)
  have hB' : (h X : ℝ) * Real.log X / X ^ θ ≤ Real.log X ^ 3 / X ^ θ := by
    apply div_le_div_of_nonneg_right _ hY.le
    calc
      _ ≤ Real.log X ^ 2 * Real.log X := mul_le_mul_of_nonneg_right hcapX hLog
      _ = _ := by ring
  let mass := (1 / X ^ θ) * ∑ N ∈ (evenBlock X (X ^ θ)).filter (fun N => N % M = a),
    normalizedSmallGoldbachCount X (h X) N
  change dist mass (primorialApprox w a / (M : ℝ)) < ε
  rw [Real.dist_eq] at hconvX ⊢
  have hmb : |mass - conv X| ≤ (h X : ℝ) * Real.log X / X ^ θ := hB
  exact (abs_sub_le mass (conv X) _).trans_lt (by linarith [hmb.trans hB'])

end Goldbach
