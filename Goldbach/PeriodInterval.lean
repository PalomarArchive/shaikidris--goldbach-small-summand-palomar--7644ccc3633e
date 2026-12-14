module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Periodic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Exact periods and the incomplete final block -/

namespace Goldbach
open Finset

theorem period_sum_shift {P : ℕ} {f : ℕ → ℂ} (hf : Function.Periodic f P) (s : ℕ) :
    ∑ i ∈ range P, f (s+i) = ∑ i ∈ range P, f i := by
  have ht := sum_range_add f s P
  rw [Nat.add_comm s P,sum_range_add] at ht
  have he : (∑ i ∈ range s, f (P+i)) = ∑ i ∈ range s, f i :=
    sum_congr rfl fun i _ => by rw [Nat.add_comm,hf i]
  rw [he,add_comm] at ht
  exact (add_left_cancel ht).symm

theorem period_zero_of_rotation {P s : ℕ} {f : ℕ → ℂ} {z : ℂ}
    (hf : Function.Periodic f P) (hz : z ≠ 1) (hr : ∀ i, f (s+i) = z*f i) :
    ∑ i ∈ range P, f i = 0 := by
  have ht := period_sum_shift hf s
  simp only [hr,← mul_sum] at ht
  have he : (z-1) * (∑ i ∈ range P, f i) = 0 := by rw [sub_mul,ht,one_mul,sub_self]
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hz)

theorem period_range_error {P : ℕ} (hp : 0 < P) {B : ℝ} (hb : 0 ≤ B)
    {f : ℕ → ℂ} (hf : Function.Periodic f P) (hm : ∀ i, ‖f i‖ ≤ B) (n : ℕ) :
    ‖(∑ i ∈ range n, f i) - (n:ℂ)/P * (∑ i ∈ range P, f i)‖ ≤ 2*P*B := by
  have hs (k : ℕ) : ‖∑ i ∈ range k, f i‖ ≤ (k:ℝ)*B := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => B) (fun i _ => hm i)).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul,card_range]
  have hp₀ : 0 < (P:ℝ) := by exact_mod_cast hp
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < P
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
      have hl := (Nat.cast_le.mpr h.le : (n:ℝ) ≤ P)
      have hu := mul_le_mul_of_nonneg_left (hs P) (by positivity : 0 ≤ (n:ℝ)/P)
      rw [← mul_assoc,div_mul_cancel₀ _ hp₀.ne'] at hu
      linarith [hs n,mul_le_mul_of_nonneg_right hl hb]
    have hh := ih (n-P) (by omega)
    have he : (∑ i ∈ range n, f i) = (∑ i ∈ range (n-P), f i) + ∑ i ∈ range P, f i := by
      rw [← period_sum_shift hf (n-P),← sum_range_add,Nat.sub_add_cancel (by omega)]
    rw [he,show (n:ℂ) / P = ((n-P:ℕ):ℂ)/P + 1 by
      rw [Nat.cast_sub (by omega : P ≤ n),sub_div,div_self (by exact_mod_cast hp.ne' : (P:ℂ) ≠ 0)]
      ring]
    rw [add_mul,one_mul,add_sub_add_right_eq_sub]
    exact hh

/-- The positive representatives 1 through n have the same complete
main term as 0 through P−1. -/
theorem period_interval_error {P : ℕ} (hp : 0 < P) {B : ℝ} (hb : 0 ≤ B)
    {f : ℕ → ℂ} (hf : Function.Periodic f P) (hm : ∀ i, ‖f i‖ ≤ B) (n : ℕ) :
    ‖(∑ i ∈ Ioc 0 n, f i) - (n:ℂ)/P * (∑ i ∈ range P, f i)‖ ≤ 2*P*B := by
  let F := fun i : ℕ => f (1+i)
  have hF : Function.Periodic F P := by
    intro i
    unfold F
    rw [← Nat.add_assoc,hf]
  have ht := period_range_error hp hb hF (fun i => hm _) n
  have hi : (∑ i ∈ range n, F i) = ∑ j ∈ Ioc 0 n, f j := by
    apply sum_nbij' (fun i => 1+i) (fun j => j-1)
    · intro i hi
      rw [mem_range] at hi
      exact mem_Ioc.mpr (by omega)
    · intro j hj
      obtain ⟨hj₁,hj₂⟩ := mem_Ioc.mp hj
      exact mem_range.mpr (by omega)
    · intro i _
      omega
    · intro j hj
      have := (mem_Ioc.mp hj).1
      omega
    · intro _ _
      rfl
  rw [hi,show (∑ i ∈ range P, F i) = ∑ i ∈ range P, f i from period_sum_shift hf 1] at ht
  exact ht

end Goldbach
