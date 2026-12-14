module
public import Mathlib
public import ConditionedCRT
@[expose] public section
namespace GoldbachEvenClasses
open Finset

/-- Exact uniform discrepancy for counting one residue class in a half-open
integer interval. This is the finite integer-source input to Appendix C. -/
theorem interval_residue_count_error (X Y q a : ℕ) (hq : 0 < q) :
    |(((Finset.Ioc X (X+Y)).filter (fun n => n ≡ a [MOD q])).card:ℚ) -
      (Y:ℚ)/(q:ℚ)| < 1 := by
  classical
  let u : ℚ := ((X+Y:ℕ):ℚ) - (a:ℚ)
  let v : ℚ := (X:ℚ) - (a:ℚ)
  have hqpos : (0:ℚ) < q := by exact_mod_cast hq
  have huv : v/(q:ℚ) ≤ u/(q:ℚ) := by
    apply div_le_div_of_nonneg_right _ hqpos.le
    dsimp [u,v]
    push_cast
    linarith
  have hfloor : ⌊v/(q:ℚ)⌋ ≤ ⌊u/(q:ℚ)⌋ := Int.floor_mono huv
  have hc := Nat.Ioc_filter_modEq_card X (X+Y) hq a
  change (((Finset.Ioc X (X+Y)).filter (fun n => n ≡ a [MOD q])).card:ℤ) =
    max (⌊u/(q:ℚ)⌋ - ⌊v/(q:ℚ)⌋) 0 at hc
  rw [max_eq_left (sub_nonneg.mpr hfloor)] at hc
  have hcq : (((Finset.Ioc X (X+Y)).filter (fun n => n ≡ a [MOD q])).card:ℚ) =
      (⌊u/(q:ℚ)⌋:ℚ) - (⌊v/(q:ℚ)⌋:ℚ) := by exact_mod_cast hc
  have hu1 := Int.floor_le (u/(q:ℚ))
  have hu2 := Int.lt_floor_add_one (u/(q:ℚ))
  have hv1 := Int.floor_le (v/(q:ℚ))
  have hv2 := Int.lt_floor_add_one (v/(q:ℚ))
  have huv' : u/(q:ℚ) - v/(q:ℚ) = (Y:ℚ)/(q:ℚ) := by
    dsimp [u,v]
    push_cast
    ring
  rw [hcq, ← huv']
  apply abs_lt.mpr
  constructor <;> linarith

/-- Two coprime residue conditions form one class modulo qW, whose count
differs from the expected interval length divided by qW by less than one. -/
theorem conditioned_interval_count_error (X Y q W a b : ℕ)
    (hq : 0 < q) (hW : 0 < W) (hc : q.Coprime W)
    (ha : a < q) (hb : b < W) :
    |(((Finset.Ioc X (X+Y)).filter (fun n => n % q = a ∧ n % W = b)).card:ℚ) -
      (Y:ℚ)/(q*W:ℕ)| < 1 := by
  classical
  obtain ⟨c,hclt,hfilter⟩ := PrimeShifts.conditioned_residue_filter_eq
    (Finset.Ioc X (X+Y)) q W a b hq hW hc ha hb
  have heq : (Finset.Ioc X (X+Y)).filter (fun n => n % (q*W) = c) =
      (Finset.Ioc X (X+Y)).filter (fun n => n ≡ c [MOD q*W]) := by
    ext n
    simp only [Finset.mem_filter, Nat.ModEq, Nat.mod_eq_of_lt hclt]
  rw [hfilter,heq]
  exact interval_residue_count_error X Y (q*W) c (Nat.mul_pos hq hW)

/-- Normalizing two unit-error counts gives the class-conditioned density
with an explicit 4W/Y error whenever Y≥2W. -/
theorem normalize_conditioned_counts (A B Y q W : ℚ)
    (hq : 1 ≤ q) (hW : 0 < W) (hY : 2*W ≤ Y)
    (hA : |A - Y/(q*W)| < 1) (hB : |B - Y/W| < 1) :
    |A/B - 1/q| ≤ 4*W/Y := by
  have hqpos : 0 < q := by linarith
  have hYpos : 0 < Y := by nlinarith
  have hscale : 2 ≤ Y/W := (le_div_iff₀ hW).2 hY
  have hBlower : Y/(2*W) ≤ B := by
    have hh := (abs_lt.mp hB).1
    have hid : Y/(2*W) = (Y/W)/2 := by ring
    rw [hid]
    linarith
  have hBpos : 0 < B := lt_of_lt_of_le (div_pos hYpos (by positivity)) hBlower
  have hid : A-B/q = (A-Y/(q*W))-(B-Y/W)/q := by field_simp; ring
  have hsmall : |(B-Y/W)/q| ≤ 1/q := by
    rw [abs_div, abs_of_pos hqpos]
    exact div_le_div_of_nonneg_right hB.le hqpos.le
  have hqinv : 1/q ≤ 1 := (div_le_one hqpos).2 hq
  have herr : |A-B/q| ≤ 2 := by
    rw [hid]
    calc
      _ ≤ |A-Y/(q*W)| + |(B-Y/W)/q| := abs_sub _ _
      _ ≤ 1 + 1/q := add_le_add hA.le hsmall
      _ ≤ 2 := by linarith
  have hquot : A/B - 1/q = (A-B/q)/B := by field_simp
  rw [hquot, abs_div, abs_of_pos hBpos]
  have hbound : 2/B ≤ 4*W/Y := by
    apply (div_le_iff₀ hBpos).2
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hYpos).2
    have hh := mul_le_mul_of_nonneg_left hBlower (show 0 ≤ 4*W by positivity)
    have heq : 4*W*(Y/(2*W)) = 2*Y := by field_simp; ring
    rw [heq] at hh
    nlinarith
  exact (div_le_div_of_nonneg_right herr hBpos.le).trans hbound

/-- The density of an additional coprime q-class among the integers in the
selected W-class differs from 1/q by at most 4W/Y. -/
theorem conditioned_interval_density_error (X Y q W a b : ℕ)
    (hq : 0 < q) (hW : 0 < W) (hc : q.Coprime W)
    (ha : a < q) (hb : b < W) (hY : 2*W ≤ Y) :
    |(((Finset.Ioc X (X+Y)).filter (fun n => n % q = a ∧ n % W = b)).card:ℚ) /
      (((Finset.Ioc X (X+Y)).filter (fun n => n % W = b)).card:ℚ) - 1/(q:ℚ)| ≤
        4*(W:ℚ)/(Y:ℚ) := by
  classical
  let A : ℚ := (((Finset.Ioc X (X+Y)).filter (fun n => n % q = a ∧ n % W = b)).card:ℚ)
  let B : ℚ := (((Finset.Ioc X (X+Y)).filter (fun n => n % W = b)).card:ℚ)
  have hA : |A - (Y:ℚ)/((q:ℚ)*(W:ℚ))| < 1 := by
    simpa [A, Nat.cast_mul] using conditioned_interval_count_error X Y q W a b hq hW hc ha hb
  have hB : |B - (Y:ℚ)/(W:ℚ)| < 1 := by
    have hf : (Finset.Ioc X (X+Y)).filter (fun n => n ≡ b [MOD W]) =
        (Finset.Ioc X (X+Y)).filter (fun n => n % W = b) := by
      ext n
      simp only [Finset.mem_filter, Nat.ModEq, Nat.mod_eq_of_lt hb]
    have hh := interval_residue_count_error X Y W b hW
    rw [hf] at hh
    exact hh
  have hq' : (1:ℚ) ≤ q := by exact_mod_cast hq
  have hW' : (0:ℚ) < W := by exact_mod_cast hW
  have hY' : (2:ℚ)*W ≤ Y := by exact_mod_cast hY
  exact normalize_conditioned_counts A B Y q W hq' hW' hY' hA hB

#print axioms interval_residue_count_error
#print axioms conditioned_interval_count_error
#print axioms normalize_conditioned_counts
#print axioms conditioned_interval_density_error
end GoldbachEvenClasses
