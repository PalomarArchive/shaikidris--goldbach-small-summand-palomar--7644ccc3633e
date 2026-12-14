module
public import MomentResidueCRT
public import Mathlib.Data.ZMod.Units
@[expose] public section
namespace PrimeShifts
open Finset

theorem unitAllowedZMod_natCast_iff {m W : ℕ} [NeZero W]
    (h : Fin m → ℤ) (x : ℕ) :
    (x : ZMod W) ∈ unitAllowedZMod h W ↔
      x.Coprime W ∧ ∀ i, shiftGoodInClass W x (h i) := by
  classical
  simp only [unitAllowedZMod, mem_filter, mem_univ, true_and,
    ZMod.isUnit_iff_coprime, shiftGoodInClass]
  constructor
  · rintro ⟨hx, hi⟩
    refine ⟨hx, fun i => ?_⟩
    have hh : IsUnit (((x : ℤ) + h i : ℤ) : ZMod W) := by
      simpa only [Int.cast_add, Int.cast_natCast] using hi i
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Int.isCoprime_iff_nat_coprime] at hh
    simpa [Nat.coprime_comm] using hh
  · rintro ⟨hx, hi⟩
    refine ⟨hx, fun i => ?_⟩
    have hh : IsUnit (((x : ℤ) + h i : ℤ) : ZMod W) := by
      rw [ZMod.coe_int_isUnit_iff_isCoprime, Int.isCoprime_iff_nat_coprime]
      simpa [Nat.coprime_comm] using hi i
    simpa only [Int.cast_add, Int.cast_natCast] using hh

theorem reducedClass_card_eq_unitAllowed {m W : ℕ} [NeZero W] (h : Fin m → ℤ) :
    ((reducedShiftClasses W).filter (fun x => ∀ i, shiftGoodInClass W x (h i))).card =
      (unitAllowedZMod h W).card := by
  classical
  apply Finset.card_bij (fun (x : ℕ) _ => (x : ZMod W))
  · intro x hx
    simp only [mem_filter, reducedShiftClasses, mem_range] at hx
    exact (unitAllowedZMod_natCast_iff h x).mpr ⟨hx.1.2, hx.2⟩
  · intro x hx y hy he
    simp only [mem_filter, reducedShiftClasses, mem_range] at hx hy
    have hv := congrArg ZMod.val he
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hx.1.1, Nat.mod_eq_of_lt hy.1.1] using hv
  · intro y hy
    refine ⟨y.val, ?_, ?_⟩
    · simp only [mem_filter, reducedShiftClasses, mem_range]
      have hy' : (y.val : ZMod W) ∈ unitAllowedZMod h W := by simpa using hy
      exact ⟨⟨ZMod.val_lt y, (unitAllowedZMod_natCast_iff h y.val).mp hy' |>.1⟩,
        (unitAllowedZMod_natCast_iff h y.val).mp hy' |>.2⟩
    · simp

#print axioms unitAllowedZMod_natCast_iff
#print axioms reducedClass_card_eq_unitAllowed
end PrimeShifts
