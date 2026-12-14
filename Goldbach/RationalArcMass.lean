module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Charging one rational approximation per frequency -/

namespace Goldbach
open Finset

/-- A reduced denominator above w has at most q possible numerators in
a complete period. Sum the resulting q/q³ by an elementary telescope. -/
theorem rational_arc_tail {w h : ℕ} (hw : 0 < w) :
    ∑ q ∈ Ioc w h, (1:ℝ)/(q:ℝ)^2 ≤ 1/(w:ℝ) := by
  by_cases hh : h ≤ w
  · rw [Ioc_eq_empty_of_le hh,sum_empty]
    positivity
  have hh' := le_of_not_ge hh
  suffices ∑ q ∈ Ioc w h, (1:ℝ)/(q:ℝ)^2 ≤ 1/(w:ℝ) - 1/(h:ℝ) from
    this.trans (sub_le_self _ (by positivity))
  clear hh
  induction h, hh' using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hset : Ioc w (n+1) = insert (n+1) (Ioc w n) := by
      ext q
      simp only [mem_Ioc,mem_insert]
      omega
    rw [hset, sum_insert (by simp)]
    have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr (hw.trans_le hn)
    have hd : (1:ℝ)/((n+1:ℕ):ℝ)^2 ≤ 1/(n:ℝ)-1/((n+1:ℕ):ℝ) := by
      push_cast
      field_simp
      linarith
    linarith

/-- If a coefficient is approximated with error E, a coefficient larger
than 2E requires no loss from the error term in its fourth moment. -/
theorem rational_arc_split {x E b d A : ℝ} {q : ℕ} (hx : 0 ≤ x)
    (hq : 0 < q) (hb : b^4 * (q:ℝ)^3 ≤ A) (h : x ≤ E+b*d) :
    x^4 ≤ 4*E^2*x^2 ∨ x^4 ≤ (16*A/(q:ℝ)^3)*d^4 := by
  by_cases hs : x ≤ 2*E
  · left
    calc
      _ = x^2 * x^2 := by ring
      _ ≤ (2*E)^2*x^2 := by gcongr
      _ = _ := by ring
  right
  have hd : x ≤ 2*b*d := by linarith
  have hb' : b^4 ≤ A/(q:ℝ)^3 := (le_div_iff₀ (by positivity)).mpr hb
  calc
    _ ≤ (2*b*d)^4 := pow_le_pow_left₀ hx hd _
    _ = (16*b^4)*d^4 := by ring
    _ ≤ (16*(A/(q:ℝ)^3))*d^4 := by gcongr
    _ = _ := by ring

/-- Sum over every possible assigned rational only after the small
coefficients have been charged to their quadratic energy. The kernel
bound is global over k, so this lemma needs no separation of arcs. -/
theorem rational_arc_fourth_bound {ι : Type*} (S : Finset ι)
    (x : ι → ℝ) (D : ℕ → ℕ → ι → ℝ) {w h : ℕ} (hw : 0 < w)
    {A B E : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hd : ∀ q ∈ Ioc w h, ∀ a ∈ range q, ∑ k ∈ S, D q a k ^ 4 ≤ B)
    (hs : ∀ k ∈ S, x k ^ 4 ≤ 4*E^2*x k^2 ∨
      ∃ q ∈ Ioc w h, ∃ a ∈ range q, x k ^ 4 ≤ (16*A/(q:ℝ)^3)*D q a k ^ 4) :
    ∑ k ∈ S, x k ^ 4 ≤ 4*E^2*(∑ k ∈ S, x k ^ 2) + 16*A*B/w := by
  let F (k : ι) (q a : ℕ) := (16*A/(q:ℝ)^3)*D q a k ^ 4
  have hF (k : ι) (q a : ℕ) : 0 ≤ F k q a := by unfold F; positivity
  have hP (k : ι) (hk : k ∈ S) :
      x k ^ 4 ≤ 4*E^2*x k^2 + ∑ q ∈ Ioc w h, ∑ a ∈ range q, F k q a := by
    rcases hs k hk with hm|⟨q,hq,a,ha,hm⟩
    · exact hm.trans (le_add_of_nonneg_right
        (sum_nonneg fun q _ => sum_nonneg fun a _ => hF k q a))
    refine hm.trans (le_add_of_nonneg_of_le (by positivity) ?_)
    exact (single_le_sum (f := F k q) (fun j _ => hF k q j) ha).trans
      (single_le_sum (f := fun i => ∑ j ∈ range i, F k i j)
        (fun i _ => sum_nonneg fun j _ => hF k i j) hq)
  refine (sum_le_sum hP).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_comm (s := S) (t := Ioc w h)]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ q ∈ Ioc w h, 16*A*B*(1/(q:ℝ)^2) := by
      refine sum_le_sum fun q hq => ?_
      have hq₀ := hw.trans (mem_Ioc.mp hq).1
      rw [sum_comm]
      refine (sum_le_sum (g := fun _ => 16*A/(q:ℝ)^3*B) ?_).trans_eq ?_
      · intro a ha
        unfold F
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hd q hq a ha) (by positivity)
      rw [sum_const, card_range, nsmul_eq_mul]
      field_simp
    _ ≤ _ := by
      rw [← mul_sum,div_eq_mul_one_div (16*A*B)]
      exact mul_le_mul_of_nonneg_left (rational_arc_tail hw) (by positivity)

end Goldbach
