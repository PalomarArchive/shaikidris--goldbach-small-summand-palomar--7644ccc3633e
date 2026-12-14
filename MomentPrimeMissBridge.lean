module
public import MomentPrimeHitCancellation
public import MomentActualSecondLower
public import DensityOneLowerAssembly
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Raw logarithmically weighted second, mixed and fourth moment bounds
supply the finite missed-prime moment interface, with the normalizing atom
bound and the target/coverage equivalence stated explicitly. -/
theorem prime_miss_moments_of_actual_moment_bounds
    (x y L Y : ℝ) (H : Finset ℤ) (M : ℕ) (w χ : ℝ → ℝ)
    (target : ℤ → ℕ → ℕ) (gap fourth C : ℝ)
    (hY : 0 < Y)
    (hprime : ∀ n ∈ primesInBlock x y, 1 ≤ n)
    (hatom : ∀ n ∈ primesInBlock x y,
      Real.log n / Y ≤ C / (primesInBlock x y).card)
    (hcoverage : ∀ n ∈ primesInBlock x y,
      ((H.filter (fun a => (target a n).Prime)).card = 0 ↔ n ∉ coveredPrimes x y H))
    (hgap : gap ≤
      (∑ n ∈ primesInBlock x y, Real.log n * (fullSimplexDivisorWeight n M w χ L H)^2) / Y -
      (∑ n ∈ primesInBlock x y, Real.log n *
        (((H.filter (fun a => (target a n).Prime)).card:ℕ):ℝ) *
        (fullSimplexDivisorWeight n M w χ L H)^2) / Y)
    (hfourth : (∑ n ∈ primesInBlock x y,
      Real.log n * (fullSimplexDivisorWeight n M w χ L H)^4) / Y ≤ fourth) :
    PrimeMissMoments x y H gap fourth C := by
  classical
  refine ⟨fun n => Real.log n / Y, fun n => fullSimplexDivisorWeight n M w χ L H,
    fun n => (H.filter (fun a => (target a n).Prime)).card, ?_, hcoverage, ?_, ?_⟩
  · intro n hn
    refine ⟨div_nonneg (Real.log_nonneg ?_) hY.le, hatom n hn⟩
    exact_mod_cast hprime n hn
  · simpa only [div_mul_eq_mul_div, ← Finset.sum_div] using hgap
  · simpa only [div_mul_eq_mul_div, ← Finset.sum_div] using hfourth

#print axioms prime_miss_moments_of_actual_moment_bounds
end PrimeShifts
