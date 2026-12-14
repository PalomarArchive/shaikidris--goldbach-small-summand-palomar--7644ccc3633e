module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # A finite partial summation bound for the residual frequency -/

namespace Goldbach
open Finset Real

private theorem positive_sum_succ (u : ℕ → ℂ) (n : ℕ) :
    ∑ i ∈ Ioc 0 (n+1), u i = (∑ i ∈ Ioc 0 n, u i) + u (n+1) := by
  have hi : Ioc 0 (n+1) = insert (n+1) (Ioc 0 n) := by
    ext i
    simp only [mem_Ioc, mem_insert]
    omega
  rw [hi,sum_insert (by simp),add_comm]

theorem finite_phase_abel (u g : ℕ → ℂ) (h : ℕ) :
    ∑ j ∈ Ioc 0 h, u j * g j =
      (∑ j ∈ Ioc 0 h, u j) * g h +
        ∑ n ∈ range h, (∑ j ∈ Ioc 0 n, u j) * (g n - g (n+1)) := by
  induction h with
  | zero => simp
  | succ n ih =>
    rw [positive_sum_succ (fun j => u j * g j), positive_sum_succ u, sum_range_succ, ih]
    ring

noncomputable def phaseDrift (x : ℝ) (j : ℕ) : ℂ :=
  Complex.exp (Complex.I * ((x * (j:ℝ):ℝ):ℂ))

theorem phaseDrift_norm (x : ℝ) (j : ℕ) : ‖phaseDrift x j‖ = 1 := by
  simp [phaseDrift,Complex.norm_exp]

theorem phaseDrift_step (x : ℝ) (j : ℕ) :
    ‖phaseDrift x j - phaseDrift x (j+1)‖ ≤ |x| := by
  have he : phaseDrift x (j+1) = phaseDrift x j * Complex.exp (Complex.I * x) := by
    unfold phaseDrift
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [norm_sub_rev, he, ← mul_sub_one, norm_mul, phaseDrift_norm, one_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem finite_phase_abel_bound (u : ℕ → ℂ) (x : ℝ) (h : ℕ) {B : ℝ}
    (hu : ∀ n ≤ h, ‖∑ j ∈ Ioc 0 n, u j‖ ≤ B) :
    ‖∑ j ∈ Ioc 0 h, u j * phaseDrift x j‖ ≤ B * (1 + h * |x|) := by
  have hb := (norm_nonneg _).trans (hu h le_rfl)
  rw [finite_phase_abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,phaseDrift_norm,mul_one]
  refine (add_le_add (hu h le_rfl) ((norm_sum_le _ _).trans
    (sum_le_sum (g := fun _ => B * |x|) ?_))).trans_eq ?_
  · intro n hn
    rw [norm_mul]
    exact mul_le_mul (hu n (mem_range.mp hn).le) (phaseDrift_step x n) (norm_nonneg _) hb
  · rw [sum_const, card_range, nsmul_eq_mul]
    ring

end Goldbach
