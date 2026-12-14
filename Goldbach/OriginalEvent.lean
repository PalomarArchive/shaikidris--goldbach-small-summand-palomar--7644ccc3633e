module
public import Goldbach.PaddedObstruction
public import Goldbach.SelectedEligibility
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter PrimeShifts
open scoped Topology

/-- If every prime complement is larger than the class modulus, the padded
zero-hit event excludes all original summands selected in that class. -/
theorem padded_zero_hit_excludes_original (W n : ℕ) (a : ZMod W)
    (P S : Finset ℕ) (hW : 0 < W) (hclass : n % W = a.val)
    (hcontain : ∀ p ∈ P, IsUnit (a-(p:ZMod W)) → p ∈ S)
    (hlarge : ∀ p ∈ P, p ≤ n ∧ W < n-p)
    (hzero : (signedPadding S).filter (fun x => (((n:ℤ)+x).toNat).Prime) = ∅) :
    ∀ p ∈ P, ¬ (n-p).Prime := by
  classical
  letI : NeZero W := ⟨Nat.ne_of_gt hW⟩
  intro p hp hprime
  obtain ⟨hpn,hlargep⟩ := hlarge p hp
  have hcop : (n-p).Coprime W := hprime.coprime_iff_not_dvd.mpr (by
    intro hd
    have := Nat.le_of_dvd hW hd
    omega)
  have hunit : IsUnit (((n-p):ℕ):ZMod W) := (ZMod.isUnit_iff_coprime _ _).2 hcop
  have ha : (n:ZMod W) = a := by
    calc
      (n:ZMod W) = ((n % W:ℕ):ZMod W) := by simp
      _ = (a.val:ZMod W) := by rw [hclass]
      _ = a := ZMod.natCast_zmod_val a
  have hunit' : IsUnit (a-(p:ZMod W)) := by
    simpa [Nat.cast_sub hpn, ha] using hunit
  have hpS := hcontain p hp hunit'
  have hmem : (-(p:ℤ)) ∈ signedPadding S := Finset.mem_image.mpr ⟨p,hpS,rfl⟩
  have heq : (((n:ℤ) + (-(p:ℤ))).toNat) = n-p := by
    rw [show (n:ℤ)+(-(p:ℤ)) = (n:ℤ)-(p:ℤ) by ring, ← Int.natCast_sub hpn, Int.toNat_natCast]
  have : (-(p:ℤ)) ∈ (signedPadding S).filter (fun x => (((n:ℤ)+x).toNat).Prime) :=
    Finset.mem_filter.mpr ⟨hmem,by simpa [heq] using hprime⟩
  rw [hzero] at this
  exact Finset.notMem_empty _ this

#print axioms padded_zero_hit_excludes_original
end GoldbachEvenClasses
