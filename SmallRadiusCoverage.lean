module
public import SmallRadiusSelectedMoment
public import MomentHitCoverage
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff Topology

/-- A prime target larger than the class modulus must have a good shift. -/
theorem shifted_prime_good_in_source_class (W b n : ℕ) (a : ℤ)
    (hW : 0 < W) (hb : n % W = b) (ht : 0 ≤ (n:ℤ)+a)
    (hp : ((n:ℤ)+a).toNat.Prime) (hlarge : W < ((n:ℤ)+a).toNat) :
    shiftGoodInClass W b a := by
  let t : ℕ := ((n:ℤ)+a).toNat
  have htcast : (t:ℤ) = (n:ℤ)+a := Int.toNat_of_nonneg ht
  have hcop : t.Coprime W := hp.coprime_iff_not_dvd.mpr (by
    intro hd
    have := Nat.le_of_dvd hW hd
    omega)
  have hmod : ((b:ℤ)+a) % (W:ℤ) = (t:ℤ) % (W:ℤ) := by
    have hnmod : ((n:ℤ) % (W:ℤ)) = (b:ℤ) := by exact_mod_cast hb
    have hbmod : ((b:ℤ) % (W:ℤ)) = (b:ℤ) := by
      rw [← hnmod, Int.emod_emod]
    rw [htcast]
    calc
      ((b:ℤ)+a) % (W:ℤ) = ((b:ℤ) % (W:ℤ) + a % (W:ℤ)) % (W:ℤ) := Int.add_emod _ _ _
      _ = (((n:ℤ) % (W:ℤ)) + a % (W:ℤ)) % (W:ℤ) := by rw [hbmod, hnmod]
      _ = ((n:ℤ)+a) % (W:ℤ) := (Int.add_emod _ _ _).symm
  unfold shiftGoodInClass Nat.Coprime at *
  change Int.gcd ((b:ℤ)+a) (W:ℤ) = 1
  rw [← Int.gcd_emod, hmod, Int.gcd_emod]
  simpa only [Int.gcd, Int.natAbs_natCast] using hcop

#print axioms shifted_prime_good_in_source_class
end PrimeShifts
