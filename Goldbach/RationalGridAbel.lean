module
public import Goldbach.PhaseAbel
public import Goldbach.RationalPhaseApprox

@[expose] public section

/-! # Transport a rational prefix estimate to a frequency of the finite grid -/

namespace Goldbach
open Finset Real

theorem intervalDFT_positive {N : ℕ} [NeZero N] (k : ZMod N) (h : ℕ) (f : ℤ → ℂ) :
    intervalDFT (Icc (1:ℤ) h) f k =
      ∑ j ∈ Ioc 0 h, f j * ZMod.stdAddChar ((j:ZMod N) * k) := by
  unfold intervalDFT
  apply sum_nbij' Int.toNat (fun j : ℕ => (j:ℤ))
  · intro i hi
    obtain ⟨ha,hb⟩ := mem_Icc.mp hi
    exact mem_Ioc.mpr (by omega)
  · intro j hj
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hj
    exact mem_Icc.mpr (by omega)
  · intro i hi
    have := (mem_Icc.mp hi).1
    omega
  · intro j _
    simp
  · intro i hi
    have h₁ := (mem_Icc.mp hi).1
    have h₂ : (i.toNat:ℤ) = i := by omega
    rw [h₂,← Int.cast_natCast i.toNat,h₂]

theorem phaseDrift_at_grid {N : ℕ} [NeZero N] (k : ZMod N) (q a j : ℕ) :
    phaseDrift (2*π*((k.val:ℝ)/N - (a:ℝ)/q)) j =
      rationalPhase q a (-j) * ZMod.stdAddChar ((j:ZMod N)*k) := by
  have he := ZMod.stdAddChar_coe (N := N) ((j:ℤ)*k.val)
  push_cast at he
  rw [ZMod.natCast_zmod_val] at he
  unfold phaseDrift rationalPhase
  rw [he,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem rational_grid_abel {N : ℕ} [NeZero N] (k : ZMod N) (h q a : ℕ)
    (f : ℤ → ℂ) (c : ℂ) {B : ℝ}
    (hu : ∀ n ≤ h, ‖∑ j ∈ Ioc 0 n, (f j * rationalPhase q a j - c)‖ ≤ B) :
    ‖intervalDFT (Icc (1:ℤ) h) f k -
      c * intervalDFT (Icc (1:ℤ) h) (fun j => rationalPhase q a (-j)) k‖ ≤
        B * (1 + h*|2*π*((k.val:ℝ)/N - (a:ℝ)/q)|) := by
  let u (j : ℕ) := f j * rationalPhase q a j - c
  have ht := finite_phase_abel_bound u (2*π*((k.val:ℝ)/N - (a:ℝ)/q)) h hu
  rw [intervalDFT_positive,intervalDFT_positive,mul_sum,← sum_sub_distrib]
  refine le_trans (le_of_eq (congrArg norm ?_)) ht
  apply sum_congr rfl
  intro j _
  have hm : rationalPhase q a j * rationalPhase q a (-j) = 1 := by
    rw [← rationalPhase_add,add_neg_cancel]
    simp [rationalPhase]
  unfold u
  rw [phaseDrift_at_grid,sub_mul,← mul_assoc (f _ * _),mul_assoc (f _),hm,mul_one]

end Goldbach
