module
public import Goldbach.PairSecondMoment
@[expose] public section

/-!
# Finite first moment on the prescribed even block

Interior large primes can be paired with every small odd prime without
leaving the prescribed block.
-/

namespace Goldbach

open Finset

/-- The first moment is between the interior and enlarged prime counts
multiplied by the number of small odd primes. The interior has left endpoint
`X` and right endpoint `X + Y - h`. -/
theorem smallGoldbachCount_firstMoment_sandwich (X Y : ℝ) (h : ℕ)
    (hX : 2 ≤ X) (hhX : (h : ℝ) ≤ X) (hhY : (h : ℝ) ≤ Y) :
    (oddPrimesUpTo h).card * (PrimeShifts.primesInBlock X (Y - h)).card ≤
        (∑ N ∈ evenBlock X Y, smallGoldbachCount h N) ∧
      (∑ N ∈ evenBlock X Y, smallGoldbachCount h N) ≤
        (oddPrimesUpTo h).card * (PrimeShifts.primesInBlock (X - h) (Y + h)).card := by
  refine ⟨?_, sum_smallGoldbachCount_le_primeCount X Y h hhX⟩
  let small := oddPrimesUpTo h
  let interior := PrimeShifts.primesInBlock X (Y - h)
  let representations := fun N : ℕ => small.filter (fun p => p ≤ N ∧ (N - p).Prime)
  let encode (a : ℕ × ℕ) : Σ _ : ℕ, ℕ := ⟨a.1 + a.2, a.1⟩
  have hupper : ⌊X + (Y - (h : ℝ))⌋₊ + h = ⌊X + Y⌋₊ := by
    rw [← Nat.floor_add_natCast (by linarith : 0 ≤ X + (Y - (h : ℝ)))]
    congr 1
    ring
  have hfloor : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
  have hcount : (small ×ˢ interior).card ≤ ((evenBlock X Y).sigma representations).card := by
    apply card_le_card_of_injOn encode
    · rintro ⟨p, q⟩ hpq
      change (p, q) ∈ small ×ˢ interior at hpq
      obtain ⟨hp, hq⟩ := mem_product.mp hpq
      obtain ⟨hpRange, hpPrime⟩ := mem_filter.mp hp
      obtain ⟨hpMin, hpMax⟩ := mem_Icc.mp hpRange
      obtain ⟨hqRange, hqPrime⟩ := mem_filter.mp hq
      obtain ⟨hqLeft, hqRight⟩ := mem_Ioc.mp hqRange
      have hpOdd := hpPrime.odd_of_ne_two (by omega)
      have hqOdd := hqPrime.odd_of_ne_two (by omega)
      change encode (p, q) ∈ (evenBlock X Y).sigma representations
      apply mem_sigma.mpr
      change p + q ∈ evenBlock X Y ∧ p ∈ representations (p + q)
      refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hpOdd.add_odd hqOdd⟩,
        mem_filter.mpr ⟨hp, by omega, ?_⟩⟩
      rwa [Nat.add_sub_cancel_left]
    · rintro ⟨p, q⟩ _ ⟨a, b⟩ _ heq
      have hstart : p = a := congrArg Sigma.snd heq
      have htotal : p + q = a + b := congrArg Sigma.fst heq
      exact Prod.ext hstart (by omega)
  rw [card_product, card_sigma] at hcount
  exact hcount

end Goldbach
