module
public import Goldbach.Definitions
public import Mathlib.Data.Finset.Sigma
@[expose] public section

/-!
# Off-diagonal Goldbach representations

An increasing pair of small summands determines a positive shift and a pair
of prime starts, one in the small primes and one in an enlarged large block.
-/

namespace Goldbach

open Finset

/-- The ordered off-diagonal count is bounded by twice the sum of the products
of the small and large prime-pair counts at each positive difference. -/
theorem factorialMoment_le_enlargedPairSum (X Y : ℝ) (h : ℕ)
    (hX : (h : ℝ) + 4 < X) :
    (∑ N ∈ evenBlock X Y, smallGoldbachCount h N * (smallGoldbachCount h N - 1)) ≤
      2 * ∑ d ∈ Icc 1 h, smallPrimePairCount h d * blockPrimePairCount (X - h) (Y + h) d := by
  let small := oddPrimesUpTo h
  let representations := fun N : ℕ => small.filter (fun p => p ≤ N ∧ (N - p).Prime)
  let increasingPairs := fun N : ℕ =>
    ((representations N) ×ˢ (representations N)).filter (fun p => p.1 < p.2)
  let pairStarts := fun d : ℕ =>
    (small.filter (fun p => p + d ∈ small)) ×ˢ
      ((intBlock (X - h) (Y + h)).filter (fun q => q.Prime ∧ (q + d).Prime))
  have hsmall : ∀ p ∈ small, p ≤ h := fun _ hp =>
    (mem_Icc.mp (mem_filter.mp hp).1).2
  have hcount : ∀ N : ℕ, 2 * (increasingPairs N).card =
      smallGoldbachCount h N * (smallGoldbachCount h N - 1) := by
    intro N
    rw [show (increasingPairs N).card = (representations N).card.choose 2
      from card_product_filter_lt]
    change 2 * (smallGoldbachCount h N).choose 2 = _
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
  have hshift : ⌊X - (h : ℝ)⌋₊ + h = ⌊X⌋₊ := by
    rw [← Nat.floor_add_natCast (by linarith : 0 ≤ X - (h : ℝ))]
    congr 1
    ring
  have hupper : X - (h : ℝ) + (Y + (h : ℝ)) = X + Y := by ring
  let encode (a : Σ _ : ℕ, ℕ × ℕ) : Σ _ : ℕ, ℕ × ℕ :=
    ⟨a.2.2 - a.2.1, a.2.1, a.1 - a.2.2⟩
  have hinj : ((evenBlock X Y).sigma increasingPairs).card ≤ ((Icc 1 h).sigma pairStarts).card := by
    apply card_le_card_of_injOn encode
    · rintro ⟨N, p, p'⟩ ha
      change (⟨N, p, p'⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ (evenBlock X Y).sigma increasingPairs at ha
      obtain ⟨hN, hpair⟩ := mem_sigma.mp ha
      obtain ⟨hmem, hlt⟩ := mem_filter.mp hpair
      obtain ⟨hp, hp'⟩ := mem_product.mp hmem
      obtain ⟨hps, hpN, hprime⟩ := mem_filter.mp hp
      obtain ⟨hp's, hp'N, hprime'⟩ := mem_filter.mp hp'
      obtain ⟨hleft, hright⟩ := mem_Ioc.mp (mem_filter.mp hN).1
      dsimp only at hlt hpN hp'N hleft hright hprime hprime'
      have hp'h := hsmall p' hp's
      change encode ⟨N, p, p'⟩ ∈ (Icc 1 h).sigma pairStarts
      apply mem_sigma.mpr
      change p' - p ∈ Icc 1 h ∧ (p, N - p') ∈ pairStarts (p' - p)
      refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_product.mpr ⟨?_, ?_⟩⟩
      · exact mem_filter.mpr ⟨hps, by rwa [show p + (p' - p) = p' by omega]⟩
      · refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by rw [hupper]; omega⟩, hprime', ?_⟩
        rwa [show N - p' + (p' - p) = N - p by omega]
    · rintro ⟨N, p, p'⟩ ha ⟨M, q, q'⟩ hb hab
      change (⟨N, p, p'⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ (evenBlock X Y).sigma increasingPairs at ha
      change (⟨M, q, q'⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ (evenBlock X Y).sigma increasingPairs at hb
      have hleft := (mem_sigma.mp ha).2
      have hright := (mem_sigma.mp hb).2
      obtain ⟨hpairs, hp_lt⟩ := mem_filter.mp hleft
      obtain ⟨hqairs, hq_lt⟩ := mem_filter.mp hright
      have hp_le := (mem_filter.mp (mem_product.mp hpairs).2).2.1
      have hq_le := (mem_filter.mp (mem_product.mp hqairs).2).2.1
      dsimp only at hp_lt hq_lt hp_le hq_le
      have hd : p' - p = q' - q := congrArg Sigma.fst hab
      have hpq : p = q := congrArg (fun a : Σ _ : ℕ, ℕ × ℕ => a.2.1) hab
      have hlarge : N - p' = M - q' := congrArg (fun a : Σ _ : ℕ, ℕ × ℕ => a.2.2) hab
      have hlargeSummand : p' = q' := by omega
      have htotal : N = M := by omega
      change (⟨N, p, p'⟩ : Σ _ : ℕ, ℕ × ℕ) = ⟨M, q, q'⟩
      rw [htotal, hpq, hlargeSummand]
  rw [card_sigma, card_sigma] at hinj
  simp only [pairStarts, card_product] at hinj
  simpa only [← hcount, ← Finset.mul_sum, smallPrimePairCount, blockPrimePairCount, small] using
    Nat.mul_le_mul_left 2 hinj

end Goldbach
