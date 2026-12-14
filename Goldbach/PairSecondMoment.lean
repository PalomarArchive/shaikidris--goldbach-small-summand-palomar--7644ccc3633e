module
public import Goldbach.PairFactorialMoment
public import Goldbach.PairSieveProduct
@[expose] public section

/-!
# Goldbach second moment with a prime-count diagonal

The diagonal retains the number of large primes in the enlarged block.
-/

namespace Goldbach

open Finset

/-- A representation determines its small prime and the large prime in the
enlarged block. This bound applies also when the cutoff is bounded. -/
theorem sum_smallGoldbachCount_le_primeCount (X Y : ℝ) (h : ℕ) (hX : (h : ℝ) ≤ X) :
    (∑ N ∈ evenBlock X Y, smallGoldbachCount h N) ≤
      (oddPrimesUpTo h).card * (PrimeShifts.primesInBlock (X - h) (Y + h)).card := by
  let representations := fun N : ℕ =>
    (oddPrimesUpTo h).filter (fun p => p ≤ N ∧ (N - p).Prime)
  let encode (a : Σ _ : ℕ, ℕ) : ℕ × ℕ := (a.2, a.1 - a.2)
  have hshift : ⌊X - (h : ℝ)⌋₊ + h = ⌊X⌋₊ := by
    rw [← Nat.floor_add_natCast (sub_nonneg.mpr hX)]
    congr 1
    ring
  have hupper : X - (h : ℝ) + (Y + (h : ℝ)) = X + Y := by ring
  have hinj : ((evenBlock X Y).sigma representations).card ≤
      ((oddPrimesUpTo h) ×ˢ PrimeShifts.primesInBlock (X - h) (Y + h)).card := by
    apply card_le_card_of_injOn encode
    · rintro ⟨N, p⟩ hp
      change (⟨N, p⟩ : Σ _ : ℕ, ℕ) ∈ (evenBlock X Y).sigma representations at hp
      obtain ⟨hN, hpRep⟩ := mem_sigma.mp hp
      obtain ⟨hpSmall, hpN, hprime⟩ := mem_filter.mp hpRep
      obtain ⟨hleft, hright⟩ := mem_Ioc.mp (mem_filter.mp hN).1
      have hph := (mem_Icc.mp (mem_filter.mp hpSmall).1).2
      dsimp only at hpN hprime hleft hright hph
      change (p, N - p) ∈ (oddPrimesUpTo h) ×ˢ PrimeShifts.primesInBlock (X - h) (Y + h)
      refine mem_product.mpr ⟨hpSmall, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, ?_⟩, hprime⟩⟩
      rw [hupper]
      omega
    · rintro ⟨N, p⟩ ha ⟨M, q⟩ hb hab
      change (⟨N, p⟩ : Σ _ : ℕ, ℕ) ∈ (evenBlock X Y).sigma representations at ha
      change (⟨M, q⟩ : Σ _ : ℕ, ℕ) ∈ (evenBlock X Y).sigma representations at hb
      have hpN := (mem_filter.mp (mem_sigma.mp ha).2).2.1
      have hqM := (mem_filter.mp (mem_sigma.mp hb).2).2.1
      dsimp only at hpN hqM
      have hpq : p = q := congrArg Prod.fst hab
      have hlarge : N - p = M - q := congrArg Prod.snd hab
      have htotal : N = M := by omega
      change (⟨N, p⟩ : Σ _ : ℕ, ℕ) = ⟨M, q⟩
      rw [htotal, hpq]
  rw [card_sigma, card_product] at hinj
  exact hinj

/-- The unnormalized second moment is at most a prime-count diagonal plus the
uniform off-diagonal sieve scale. The large-prime count remains explicit. -/
theorem sum_smallGoldbachCount_sq_le :
    ∃ T C : ℝ, 0 < T ∧ 0 < C ∧ ∀ (h : ℕ) (X Y : ℝ),
      (h : ℝ) + 4 < X → T ≤ (h : ℝ) → T ≤ Y + h →
      (∑ N ∈ evenBlock X Y, (smallGoldbachCount h N : ℝ)^2) ≤
        (oddPrimesUpTo h).card * (PrimeShifts.primesInBlock (X - h) (Y + h)).card +
          C * ((h : ℝ) / Real.log h)^2 * ((Y + h) / (Real.log (Y + h))^2) := by
  obtain ⟨threshold, constant, hthreshold, hconstant, hproducts⟩ := sum_primePairProducts_le
  refine ⟨threshold, 2 * constant, hthreshold, by positivity, ?_⟩
  intro h X Y hX hh hY
  have hdiagonal :
      ((∑ N ∈ evenBlock X Y, smallGoldbachCount h N : ℕ) : ℝ) ≤
        ((oddPrimesUpTo h).card : ℝ) * (PrimeShifts.primesInBlock (X - h) (Y + h)).card := by
    exact_mod_cast sum_smallGoldbachCount_le_primeCount X Y h (by linarith)
  have hoff :
      ((∑ N ∈ evenBlock X Y, smallGoldbachCount h N * (smallGoldbachCount h N - 1) : ℕ) : ℝ) ≤
        2 * ∑ d ∈ Icc 1 h, (smallPrimePairCount h d : ℝ) *
          blockPrimePairCount (X - h) (Y + h) d := by
    exact_mod_cast factorialMoment_le_enlargedPairSum X Y h hX
  have hprod := mul_le_mul_of_nonneg_left
    (hproducts h (X - h) (Y + h) (by linarith) hh hY) (by norm_num : (0 : ℝ) ≤ 2)
  have hpoint (r : ℕ) : r ^ 2 = r + r * (r - 1) := by
    cases r with
    | zero => simp
    | succ r => simp [pow_two, Nat.mul_succ, Nat.add_comm]
  have hsplit :
      (∑ N ∈ evenBlock X Y, smallGoldbachCount h N ^ 2) =
        (∑ N ∈ evenBlock X Y, smallGoldbachCount h N) +
          (∑ N ∈ evenBlock X Y, smallGoldbachCount h N * (smallGoldbachCount h N - 1)) := by
    simp_rw [hpoint, sum_add_distrib]
  calc
    _ = ((∑ N ∈ evenBlock X Y, smallGoldbachCount h N ^ 2 : ℕ) : ℝ) := by norm_cast
    _ = _ + ((∑ N ∈ evenBlock X Y, smallGoldbachCount h N * (smallGoldbachCount h N - 1) : ℕ) : ℝ) := by
      rw [hsplit, Nat.cast_add]
    _ ≤ _ := by
      simpa only [mul_assoc] using add_le_add hdiagonal (hoff.trans hprod)

end Goldbach
