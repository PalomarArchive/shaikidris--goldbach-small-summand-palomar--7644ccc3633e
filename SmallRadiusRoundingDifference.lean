module
public import SmallRadiusUniformRealObstructionsEndpoint
@[expose] public section
namespace PrimeShifts
open Finset
open scoped ContDiff SchwartzMap Topology

/-- Integer intervals with endpoints at distance at most one can differ only
at the four boundary positions. -/
theorem nearby_interval_difference_bound (a b c d : ℕ)
    (hac : a ≤ c + 1) (hca : c ≤ a + 1)
    (hbd : b ≤ d + 1) (hdb : d ≤ b + 1) :
    ((Ioc a b \ Ioc c d) ∪ (Ioc c d \ Ioc a b)).card ≤ 4 := by
  apply le_trans (card_le_card (t := ({a+1,c+1,b,d} : Finset ℕ)) ?_) Finset.card_le_four
  intro x hx
  simp only [mem_union,mem_sdiff,mem_Ioc,mem_insert,mem_singleton] at hx ⊢
  omega

/-- Filtering the intervals by primality cannot increase the boundary error. -/
theorem nearby_prime_block_difference_bound (a b c d : ℕ)
    (hac : a ≤ c + 1) (hca : c ≤ a + 1)
    (hbd : b ≤ d + 1) (hdb : d ≤ b + 1) :
    (((Ioc a b).filter Nat.Prime \ (Ioc c d).filter Nat.Prime) ∪
     ((Ioc c d).filter Nat.Prime \ (Ioc a b).filter Nat.Prime)).card ≤ 4 := by
  apply le_trans (card_le_card ?_) (nearby_interval_difference_bound a b c d hac hca hbd hdb)
  intro x hx
  simp only [mem_union,mem_sdiff,mem_filter,mem_Ioc] at hx ⊢
  tauto

/-- The rounded full block and the real-endpoint full block differ in at
most four prime sources, including all floor and ceiling edge cases. -/
theorem rounded_full_prime_difference_bound (θ L : ℝ) :
    (((roundedFullPrimes θ L) \ primesInBlock (Real.exp L) (Real.exp (θ*L))) ∪
     (primesInBlock (Real.exp L) (Real.exp (θ*L)) \ roundedFullPrimes θ L)).card ≤ 4 := by
  let X := Real.exp L
  let Y := Real.exp (θ*L)
  have hx : 0 ≤ X := (Real.exp_pos _).le
  have hy : 0 ≤ Y := (Real.exp_pos _).le
  have hfX := Nat.floor_le hx
  have hcX := Nat.le_ceil X
  have hcX' := Nat.ceil_lt_add_one hx
  have hfY := Nat.floor_le hy
  have hfY' := Nat.lt_floor_add_one Y
  have hfXY := Nat.floor_le (add_nonneg hx hy)
  have hfXY' := Nat.lt_floor_add_one (X+Y)
  have hlow1 : ⌈X⌉₊ ≤ ⌊X⌋₊ + 1 := Nat.ceil_le_floor_add_one X
  have hlow2 : ⌊X⌋₊ ≤ ⌈X⌉₊ + 1 := by
    have h : (⌊X⌋₊:ℝ) ≤ (⌈X⌉₊:ℝ) := le_trans hfX hcX
    exact Nat.le_add_right _ _ |>.trans' (by exact_mod_cast h)
  have hu1 : ⌈X⌉₊ + ⌊Y⌋₊ ≤ ⌊X+Y⌋₊ + 1 := by
    have h : ((⌈X⌉₊ + ⌊Y⌋₊:ℕ):ℝ) < (⌊X+Y⌋₊:ℝ) + 2 := by push_cast; linarith
    have : ⌈X⌉₊ + ⌊Y⌋₊ < ⌊X+Y⌋₊ + 2 := by exact_mod_cast h
    omega
  have hu2 : ⌊X+Y⌋₊ ≤ ⌈X⌉₊ + ⌊Y⌋₊ + 1 := by
    have h : (⌊X+Y⌋₊:ℝ) < ((⌈X⌉₊ + ⌊Y⌋₊:ℕ):ℝ) + 1 := by push_cast; linarith
    have : ⌊X+Y⌋₊ < ⌈X⌉₊ + ⌊Y⌋₊ + 1 := by exact_mod_cast h
    omega
  have h := nearby_prime_block_difference_bound ⌈X⌉₊ (⌈X⌉₊+⌊Y⌋₊) ⌊X⌋₊ ⌊X+Y⌋₊ hlow1 hlow2 hu1 hu2
  simpa only [roundedFullPrimes, roundedFullX, roundedFullY, primesInBlock,
    ← Nat.cast_add, Nat.floor_natCast, X, Y] using h

/-- The same four-source bound holds after removing primes covered by any
fixed shift list; coverage is a source-local predicate. -/
theorem rounded_full_missed_difference_bound (θ L : ℝ) (H : Finset ℤ) :
    let P := roundedFullPrimes θ L
    let Q := primesInBlock (Real.exp L) (Real.exp (θ*L))
    let A := P \ coveredPrimes (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) H
    let B := Q \ coveredPrimes (Real.exp L) (Real.exp (θ*L)) H
    ((A \ B) ∪ (B \ A)).card ≤ 4 := by
  apply le_trans (Finset.card_le_card ?_) (rounded_full_prime_difference_bound θ L)
  intro x hx
  simp only [Finset.mem_union, Finset.mem_sdiff, coveredPrimes, Finset.mem_filter] at hx ⊢
  simp only [roundedFullPrimes] at hx ⊢
  rcases hx with ⟨⟨hp,hn⟩,hnot⟩ | ⟨⟨hq,hn⟩,hnot⟩
  · left
    refine ⟨hp, ?_⟩
    intro hq
    apply hnot
    refine ⟨hq, ?_⟩
    intro h
    exact hn ⟨hp,h.2⟩
  · right
    refine ⟨hq, ?_⟩
    intro hp
    apply hnot
    refine ⟨hp, ?_⟩
    intro h
    exact hn ⟨hq,h.2⟩

#print axioms rounded_full_missed_difference_bound
#print axioms rounded_full_prime_difference_bound
#print axioms nearby_interval_difference_bound
#print axioms nearby_prime_block_difference_bound
end PrimeShifts
