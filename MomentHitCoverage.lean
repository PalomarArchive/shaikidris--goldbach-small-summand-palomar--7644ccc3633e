module
public import MomentPrimeMissBridge
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff Topology

/-- A target equal to the signed shifted value gives exactly the paper's
external-prime coverage predicate, including targets outside the block. -/
theorem shifted_prime_hit_zero_iff_not_covered (x y : ℝ) (H : Finset ℤ)
    (target : ℤ → ℕ → ℕ) (n : ℕ) (hn : n ∈ primesInBlock x y)
    (htarget : ∀ a ∈ H, (n:ℤ) + a = (target a n:ℤ)) :
    (H.filter (fun a => (target a n).Prime)).card = 0 ↔
      n ∉ coveredPrimes x y H := by
  classical
  have heq : (∃ a ∈ H, (target a n).Prime) ↔
      ∃ a ∈ H, 0 ≤ (n:ℤ) + a ∧ ((n:ℤ) + a).toNat.Prime := by
    constructor
    · rintro ⟨a,ha,hp⟩
      refine ⟨a,ha,?_,?_⟩
      · rw [htarget a ha]; exact Int.natCast_nonneg _
      · simpa [htarget a ha] using hp
    · rintro ⟨a,ha,_,hp⟩
      exact ⟨a,ha,by simpa [htarget a ha] using hp⟩
  have hz : (H.filter (fun a => (target a n).Prime)).card = 0 ↔
      ¬ ∃ a ∈ H, (target a n).Prime := by
    simp
  have hc : n ∈ coveredPrimes x y H ↔
      ∃ a ∈ H, 0 ≤ (n:ℤ) + a ∧ ((n:ℤ) + a).toNat.Prime := by
    simp [coveredPrimes,hn]
  rw [hz,hc,← heq]

theorem prime_miss_moments_of_shifted_targets
    (x y L Y : ℝ) (H : Finset ℤ) (M : ℕ) (w χ : ℝ → ℝ)
    (target : ℤ → ℕ → ℕ) (gap fourth C : ℝ)
    (hY : 0 < Y)
    (hprime : ∀ n ∈ primesInBlock x y, 1 ≤ n)
    (hatom : ∀ n ∈ primesInBlock x y,
      Real.log n / Y ≤ C / (primesInBlock x y).card)
    (htarget : ∀ n ∈ primesInBlock x y, ∀ a ∈ H, (n:ℤ) + a = (target a n:ℤ))
    (hgap : gap ≤
      (∑ n ∈ primesInBlock x y, Real.log n * (fullSimplexDivisorWeight n M w χ L H)^2) / Y -
      (∑ n ∈ primesInBlock x y, Real.log n *
        (((H.filter (fun a => (target a n).Prime)).card:ℕ):ℝ) *
        (fullSimplexDivisorWeight n M w χ L H)^2) / Y)
    (hfourth : (∑ n ∈ primesInBlock x y,
      Real.log n * (fullSimplexDivisorWeight n M w χ L H)^4) / Y ≤ fourth) :
    PrimeMissMoments x y H gap fourth C := by
  apply prime_miss_moments_of_actual_moment_bounds x y L Y H M w χ target gap fourth C
    hY hprime hatom ?_ hgap hfourth
  intro n hn
  exact shifted_prime_hit_zero_iff_not_covered x y H target n hn (htarget n hn)

#print axioms shifted_prime_hit_zero_iff_not_covered
#print axioms prime_miss_moments_of_shifted_targets
end PrimeShifts
