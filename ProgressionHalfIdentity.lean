module
public import ProgressionRoundedHalf
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- Rounding the right-half endpoints preserves its prime sources exactly. -/
theorem right_half_rounded_primes_eq (θ L : ℝ) :
    primesInBlock (rightHalfStart θ L) (rightHalfLength θ L) =
      primesInBlock (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) := by
  have hab : rightHalfStart θ L ≤ rightHalfEnd θ L := by
    unfold rightHalfStart rightHalfEnd
    apply Nat.floor_le_floor
    have hh := Real.exp_pos (θ*L)
    linarith
  unfold primesInBlock
  have hs : rightHalfStart θ L + rightHalfLength θ L = rightHalfEnd θ L := by
    unfold rightHalfLength
    omega
  have he : Real.exp L + Real.exp (θ*L)/2 + Real.exp (θ*L)/2 =
      Real.exp L + Real.exp (θ*L) := by ring
  rw [← Nat.cast_add, Nat.floor_natCast, Nat.floor_natCast, hs, he]
  rfl

/-- The same endpoint identity preserves every von Mangoldt residue sum. -/
theorem right_half_rounded_mangoldt_eq (θ L : ℝ) (q a : ℕ) :
    mangoldtBlockResidue (rightHalfStart θ L) (rightHalfLength θ L) q a =
      mangoldtBlockResidue (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q a := by
  have hab : rightHalfStart θ L ≤ rightHalfEnd θ L := by
    unfold rightHalfStart rightHalfEnd
    apply Nat.floor_le_floor
    have hh := Real.exp_pos (θ*L)
    linarith
  have hs : rightHalfStart θ L + rightHalfLength θ L = rightHalfEnd θ L := by
    unfold rightHalfLength
    omega
  have he : Real.exp L + Real.exp (θ*L)/2 + Real.exp (θ*L)/2 =
      Real.exp L + Real.exp (θ*L) := by ring
  unfold mangoldtBlockResidue
  rw [← Nat.cast_add, Nat.floor_natCast, Nat.floor_natCast, hs, he]
  rfl

#print axioms right_half_rounded_mangoldt_eq
#print axioms right_half_rounded_primes_eq
end PrimeShifts
