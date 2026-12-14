module
public import Goldbach.RationalArcEnergy
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-! # Rational approximation to a discrete frequency, including the endpoint one -/

namespace Goldbach
open Finset Real

theorem rationalPhase_add (q a : ℕ) (j k : ℤ) :
    rationalPhase q a (j+k) = rationalPhase q a j * rationalPhase q a k := by
  unfold rationalPhase
  rw [← Complex.exp_add,Int.cast_add]
  congr 1
  ring

theorem rationalPhase_eq_one {a q : ℕ} (hq : 0 < q) (ha : a.Coprime q) (j : ℕ) :
    rationalPhase q a j = 1 ↔ q ∣ j := by
  let : NeZero q := ⟨hq.ne'⟩
  have he : rationalPhase q a j = ZMod.stdAddChar ((↑(a*j):ZMod q)) := by
    have h := ZMod.stdAddChar_coe (N := q) ((a*j:ℕ):ℤ)
    push_cast at h
    unfold rationalPhase
    rw [← Nat.cast_mul] at h
    rw [h]
    push_cast
    ring_nf
  rw [he, ← (ZMod.stdAddChar (N := q)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff,
    ZMod.natCast_eq_zero_iff,ha.symm.dvd_mul_left]

theorem rationalPhase_periodic {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) :
    Function.Periodic (fun j : ℕ => rationalPhase q a j) q := by
  intro i
  simp only [Nat.cast_add,rationalPhase_add,(rationalPhase_eq_one hq ha q).mpr (dvd_refl _),mul_one]

/-- A reduced approximant in [0,1]. The numerator can equal the denominator
only at 1/1, which has no residual contribution for any primorial. -/
theorem rational_grid_approx (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (T : ℕ) (hT : 0 < T) :
    ∃ q a : ℕ, 0 < q ∧ q ≤ T ∧ a ≤ q ∧ a.Coprime q ∧
      |x - a/(q:ℝ)| ≤ 1 / (((T:ℝ)+1)*q) := by
  obtain ⟨r, hr, hd⟩ := exists_rat_abs_sub_le_and_den_le x hT
  have hq : 0 < (r.den:ℝ) := Nat.cast_pos.mpr r.den_pos
  have hT' : 0 < (T:ℝ) := Nat.cast_pos.mpr hT
  have ht : |x-(r:ℝ)| < 1/(r.den:ℝ) :=
    hr.trans_lt (one_div_lt_one_div_of_lt hq (by nlinarith))
  rw [Rat.cast_def] at ht
  obtain ⟨h₁,h₂⟩ := abs_lt.mp ht
  have hp : (0:ℝ) ≤ r.num := by
    by_contra! hn
    have hn' : r.num ≤ -1 := by
      have : r.num < 0 := by exact_mod_cast hn
      omega
    have : (r.num:ℝ) / r.den ≤ -1/(r.den:ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hn') hq.le
    rw [neg_div] at this
    linarith
  have hu : (r.num:ℝ) ≤ (r.den:ℝ) := by
    by_contra! hn
    have hn' : (r.den:ℤ)+1 ≤ r.num := by
      have : (r.den:ℤ) < r.num := by exact_mod_cast hn
      omega
    have : ((r.den:ℝ)+1)/r.den ≤ (r.num:ℝ) / r.den :=
      div_le_div_of_nonneg_right (by exact_mod_cast hn') hq.le
    rw [add_div,div_self hq.ne'] at this
    linarith
  have hp' : 0 ≤ r.num := by exact_mod_cast hp
  refine ⟨r.den,r.num.natAbs,r.den_pos,hd,?_,r.reduced,?_⟩
  · have hle : r.num ≤ r.den := by exact_mod_cast hu
    omega
  have ha : (r.num.natAbs:ℝ) = (r.num:ℝ) := by
    have : (r.num.natAbs:ℤ) = r.num := by omega
    rw [← Int.cast_natCast, this]
  rw [ha,← Rat.cast_def]
  exact hr

end Goldbach
