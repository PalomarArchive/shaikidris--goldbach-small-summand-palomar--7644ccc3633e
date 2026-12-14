module
public import Goldbach.PairPositiveMajorant
public import Mathlib.Data.Finset.Sigma
@[expose] public section

/-!
# One-sided comparison of the prescribed Goldbach pair moment

Each positive-difference pair counted in the prescribed block gives two
ordered representations in the block enlarged at its right endpoint.
-/

namespace Goldbach

open Finset

private theorem twice_pairSum_le_enlargedCountSquares (X Y : ℝ) (h : ℕ)
    (hX : 2 ≤ X) (hY : 0 ≤ Y) :
    2 * ∑ d ∈ Icc 1 h, smallPrimePairCount h d * blockPrimePairCount X Y d ≤
      ∑ N ∈ evenBlock X (Y + h), smallGoldbachCount h N ^ 2 := by
  let small := oddPrimesUpTo h
  let reps := fun N : ℕ => small.filter (fun p => p ≤ N ∧ (N - p).Prime)
  let increasingPairs := fun N : ℕ => ((reps N) ×ˢ (reps N)).filter (fun p => p.1 < p.2)
  let pairStarts := fun d : ℕ =>
    (small.filter (fun p => p + d ∈ small)) ×ˢ
      ((intBlock X Y).filter (fun q => q.Prime ∧ (q + d).Prime))
  let encode (a : Σ _ : ℕ, ℕ × ℕ) : Σ _ : ℕ, ℕ × ℕ :=
    ⟨a.2.2 + (a.2.1 + a.1), a.2.1, a.2.1 + a.1⟩
  have hright : ⌊X + (Y + (h : ℝ))⌋₊ = ⌊X + Y⌋₊ + h := by
    rw [← add_assoc, Nat.floor_add_natCast (by linarith)]
  have hleft : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
  have hinj : ((Icc 1 h).sigma pairStarts).card ≤ ((evenBlock X (Y + h)).sigma increasingPairs).card := by
    apply card_le_card_of_injOn encode
    · rintro ⟨d, p, q⟩ ha
      change (⟨d, p, q⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ (Icc 1 h).sigma pairStarts at ha
      obtain ⟨hd, hpair⟩ := mem_sigma.mp ha
      obtain ⟨hp, hq⟩ := mem_product.mp hpair
      obtain ⟨hpSmall, hpShift⟩ := mem_filter.mp hp
      obtain ⟨hqBlock, hqPrime, hqShift⟩ := mem_filter.mp hq
      obtain ⟨hqLeft, hqRight⟩ := mem_Ioc.mp hqBlock
      obtain ⟨hpShiftRange, hpShiftPrime⟩ := mem_filter.mp hpShift
      obtain ⟨hpShiftMin, hpShiftMax⟩ := mem_Icc.mp hpShiftRange
      have hdpos := (mem_Icc.mp hd).1
      dsimp only at hqPrime hqShift hqLeft hqRight hpShiftMin hpShiftMax hpShiftPrime hdpos
      have hqOdd := hqPrime.odd_of_ne_two (by omega)
      have hpShiftOdd := hpShiftPrime.odd_of_ne_two (by omega)
      change encode ⟨d, p, q⟩ ∈ (evenBlock X (Y + h)).sigma increasingPairs
      apply mem_sigma.mpr
      change q + (p + d) ∈ evenBlock X (Y + h) ∧
        (p, p + d) ∈ increasingPairs (q + (p + d))
      refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by rw [hright]; omega⟩,
        hqOdd.add_odd hpShiftOdd⟩, ?_⟩
      refine mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_filter.mpr ⟨hpSmall, by omega, ?_⟩,
          mem_filter.mpr ⟨hpShift, by omega, ?_⟩⟩, by dsimp only; omega⟩
      · rwa [show q + (p + d) - p = q + d by omega]
      · rwa [Nat.add_sub_cancel]
    · rintro ⟨d, p, q⟩ _ ⟨e, r, s⟩ _ heq
      have htotal : q + (p + d) = s + (r + e) := congrArg Sigma.fst heq
      have hp : p = r := congrArg (fun a : Σ _ : ℕ, ℕ × ℕ => a.2.1) heq
      have hshift : p + d = r + e := congrArg (fun a : Σ _ : ℕ, ℕ × ℕ => a.2.2) heq
      have hd : d = e := by omega
      have hq : q = s := by omega
      change (⟨d, p, q⟩ : Σ _ : ℕ, ℕ × ℕ) = ⟨e, r, s⟩
      rw [hd, hp, hq]
  have hcount (N : ℕ) : 2 * (increasingPairs N).card ≤ smallGoldbachCount h N ^ 2 := by
    rw [show (increasingPairs N).card = (reps N).card.choose 2 from card_product_filter_lt]
    change 2 * (smallGoldbachCount h N).choose 2 ≤ _
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd, pow_two]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  rw [card_sigma, card_sigma] at hinj
  have hsum := Nat.mul_le_mul_left 2 hinj
  simp only [pairStarts, card_product, mul_sum] at hsum
  simpa only [mul_sum, smallPrimePairCount, blockPrimePairCount, small] using
    hsum.trans (sum_le_sum fun N _ => hcount N)

private theorem enlargedCountSquares_le_add_rightTail (X Y : ℝ) (h : ℕ)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    (∑ N ∈ evenBlock X (Y + h), (smallGoldbachCount h N : ℝ)^2) ≤
      (∑ N ∈ evenBlock X Y, (smallGoldbachCount h N : ℝ)^2) +
        (h : ℝ) * ((oddPrimesUpTo h).card : ℝ)^2 := by
  let E := evenBlock X Y
  let enlarged := evenBlock X (Y + h)
  let tail := enlarged \ E
  have hfloor : ⌊X + (Y + (h : ℝ))⌋₊ = ⌊X + Y⌋₊ + h := by
    rw [← add_assoc, Nat.floor_add_natCast (by linarith)]
  have hsub : E ⊆ enlarged := by
    intro N hn
    obtain ⟨hnBlock, hEven⟩ := mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hnBlock
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo, by rw [hfloor]; omega⟩, hEven⟩
  have htail : tail ⊆ Ioc ⌊X + Y⌋₊ (⌊X + Y⌋₊ + h) := by
    intro N hn
    obtain ⟨hnBig, hnSmall⟩ := mem_sdiff.mp hn
    obtain ⟨hnBlock, hEven⟩ := mem_filter.mp hnBig
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hnBlock
    refine mem_Ioc.mpr ⟨?_, hfloor ▸ hhi⟩
    exact lt_of_not_ge (fun hup => hnSmall (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo, hup⟩, hEven⟩))
  have hcard : tail.card ≤ h :=
    (card_le_card htail).trans_eq (by rw [Nat.card_Ioc, Nat.add_sub_cancel_left])
  have htailSum : (∑ N ∈ tail, (smallGoldbachCount h N : ℝ)^2) ≤
      (h : ℝ) * ((oddPrimesUpTo h).card : ℝ)^2 := calc
    _ ≤ ∑ _N ∈ tail, ((oddPrimesUpTo h).card : ℝ)^2 := by
      apply sum_le_sum
      intro N _
      have hc : smallGoldbachCount h N ≤ (oddPrimesUpTo h).card := card_filter_le _ _
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hc) 2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg _)
  change (∑ N ∈ enlarged, (smallGoldbachCount h N : ℝ)^2) ≤
    (∑ N ∈ E, (smallGoldbachCount h N : ℝ)^2) + _
  rw [← sum_sdiff hsub]
  linarith

/-- The actual prescribed pair moment is at most the normalized count moment
plus the cost of the right tail of length `h`. The diagonal is discarded in
the comparison, so the bound places no lower asymptotic condition on `K_h`. -/
theorem goldbachPairMoment_le_countMoment_add_rightTail
    (X Y : ℝ) (h : ℕ) (hX : 2 ≤ X) (hY : 0 < Y) (hh : 3 ≤ h) :
    goldbachPairMoment X Y h ≤ blockL2Sq X Y (normalizedSmallGoldbachCount X h) +
      (h : ℝ) * (Real.log X)^2 / Y := by
  let K : ℝ := (oddPrimesUpTo h).card
  let L := Real.log X
  let scale := L^2 / (Y * K^2)
  have hK : 0 < K := Nat.cast_pos.mpr (card_pos.mpr ⟨3, mem_filter.mpr
    ⟨mem_Icc.mpr ⟨le_rfl, hh⟩, Nat.prime_three⟩⟩)
  have hscale : 0 ≤ scale := by dsimp only [scale]; positivity
  have hstarts : 2 * (∑ d ∈ Icc 1 h, (smallPrimePairCount h d : ℝ) * blockPrimePairCount X Y d) ≤
      ∑ N ∈ evenBlock X (Y + h), (smallGoldbachCount h N : ℝ)^2 := by
    exact_mod_cast twice_pairSum_le_enlargedCountSquares X Y h hX hY.le
  have htail := enlargedCountSquares_le_add_rightTail X Y h (by linarith) hY.le
  have hnorm : scale * (∑ N ∈ evenBlock X Y, (smallGoldbachCount h N : ℝ)^2) =
      blockL2Sq X Y (normalizedSmallGoldbachCount X h) := by
    simp only [blockL2Sq, normalizedSmallGoldbachCount, mul_pow, ← mul_sum]
    change scale * _ = (1 / Y) * ((L / K)^2 * ∑ N ∈ evenBlock X Y, (smallGoldbachCount h N : ℝ)^2)
    dsimp only [scale]
    field_simp [hY.ne', hK.ne']
  calc
    _ = scale * (2 * ∑ d ∈ Icc 1 h, (smallPrimePairCount h d : ℝ) * blockPrimePairCount X Y d) := by
      unfold goldbachPairMoment
      change (2 * L^2 / (Y * K^2)) * _ = scale * _
      dsimp only [scale]
      ring
    _ ≤ scale * (∑ N ∈ evenBlock X Y, (smallGoldbachCount h N : ℝ)^2 + (h : ℝ) * K^2) :=
      mul_le_mul_of_nonneg_left (hstarts.trans htail) hscale
    _ = _ := by
      rw [mul_add, hnorm]
      congr 1
      dsimp only [scale, L]
      field_simp [hY.ne', hK.ne']

end Goldbach
