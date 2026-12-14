module
public import SmallRadiusCoverage
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set

/-- On the specified source class, removing inadmissible shifts preserves
coverage provided every prime target is larger than the modulus. -/
theorem coverage_filter_good_iff (X Y : ℝ) (H : Finset ℤ) (W b n : ℕ)
    (hW : 0 < W) (hb : n % W = b)
    (hlarge : ∀ a ∈ H, ((n:ℤ)+a).toNat.Prime → W < ((n:ℤ)+a).toNat) :
    n ∈ coveredPrimes X Y H ↔
      n ∈ coveredPrimes X Y (H.filter (shiftGoodInClass W b)) := by
  classical
  simp only [coveredPrimes, Finset.mem_filter]
  constructor
  · rintro ⟨hn, a, ha, hnonneg, hp⟩
    exact ⟨hn, a, ⟨ha, shifted_prime_good_in_source_class W b n a hW hb hnonneg hp (hlarge a ha hp)⟩, hnonneg, hp⟩
  · rintro ⟨hn, a, ha, hnonneg, hp⟩
    exact ⟨hn, a, ha.1, hnonneg, hp⟩

/-- If every shift has magnitude at most D and the source exceeds W + D,
all shifted targets are positive and larger than the class modulus. -/
theorem coverage_filter_good_of_source_gap (X Y : ℝ) (H : Finset ℤ) (W b n : ℕ) (D : ℤ)
    (hW : 0 < W) (hb : n % W = b) (hsource : (W:ℤ)+D < n)
    (hshifts : ∀ a ∈ H, |a| ≤ D) :
    n ∈ coveredPrimes X Y H ↔
      n ∈ coveredPrimes X Y (H.filter (shiftGoodInClass W b)) := by
  apply coverage_filter_good_iff X Y H W b n hW hb
  intro a ha _
  have hlow := neg_abs_le a
  have hab := hshifts a ha
  have htarget : (W:ℤ) < (n:ℤ)+a := by omega
  have hpos : 0 ≤ (n:ℤ)+a := by omega
  have htcast : ((((n:ℤ)+a).toNat):ℤ) = (n:ℤ)+a := Int.toNat_of_nonneg hpos
  have hh : (W:ℤ) < ((((n:ℤ)+a).toNat):ℤ) := by rw [htcast]; exact htarget
  exact_mod_cast hh

#print axioms coverage_filter_good_iff
#print axioms coverage_filter_good_of_source_gap
end PrimeShifts
