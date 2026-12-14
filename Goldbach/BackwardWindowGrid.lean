module
public import Goldbach.Definitions
public import PrimeWindowPowers

@[expose] public section

/-! # Exact transfer to the backward windows of the Goldbach convolution -/

namespace Goldbach
open Finset Real PrimeShifts

private theorem backward_log_variation {X Y q : ℝ} (hx : 0 < X) (hy : 0 ≤ Y)
    (hsmall : 4*Y ≤ X) (hl : X-Y ≤ q) (hu : q ≤ X+Y) :
    |log X - log q| ≤ 2*Y/X := by
  have hq : 0 < q := by linarith
  rw [abs_le]
  constructor
  · have hh := log_le_sub_one_of_pos (div_pos hq hx)
    rw [log_div hq.ne' hx.ne'] at hh
    have hq' : q/X ≤ 1+2*Y/X := by
      field_simp
      linarith
    linarith
  have hh := log_le_sub_one_of_pos (div_pos hx hq)
  rw [log_div hx.ne' hq.ne'] at hh
  refine hh.trans ?_
  rw [div_sub_one hq.ne',div_le_div_iff₀ hq hx]
  nlinarith only [mul_le_mul_of_nonneg_right (show X-q ≤ Y by linarith) hx.le,
    mul_le_mul_of_nonneg_left (show X ≤ 2*q by linarith) hy]

/-- The left endpoint n−h is included and n is excluded. The corresponding
forward grid therefore starts at n−h−1, even at a prime endpoint. -/
theorem backward_window_log_error {X Y : ℝ} (hx : 0 < X) (hy : 0 ≤ Y)
    (hsmall : 4*Y ≤ X) {h n : ℕ} (hh : 0 < h) (hhY : (h:ℝ) ≤ Y)
    (hn : n ∈ intBlock X Y) (w a : ℕ) :
    |log X * (((Ico (n-h) n).filter (fun q => q.Prime ∧ q % w = a)).card:ℝ) -
      windowTheta w a (n-(h+1)) h| ≤ h * (2*Y/X) := by
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
  have hnX : X ≤ (n:ℝ) :=
    (Nat.lt_floor_add_one X).le.trans (by exact_mod_cast Nat.succ_le_of_lt h₁)
  have hnY : (n:ℝ) ≤ X+Y := (Nat.cast_le.mpr h₂).trans (Nat.floor_le (by positivity))
  have hhn : h < n := by exact_mod_cast (show (h:ℝ) < n by linarith)
  let S := (Ico (n-h) n).filter (fun q => q.Prime ∧ q % w = a)
  have heq : ((Ioc (n-(h+1)) (n-(h+1)+h)).filter (fun q => q % w = a)).filter Nat.Prime = S := by
    ext q
    have hw : n-(h+1) < q ∧ q ≤ n-(h+1)+h ↔ n-h ≤ q ∧ q < n := by omega
    simp only [S,mem_filter,mem_Ioc,mem_Ico,hw]
    tauto
  have hc : (S.card:ℝ) ≤ h := by
    have ht := card_filter_le (Ico (n-h) n) (fun q => q.Prime ∧ q % w = a)
    rw [Nat.card_Ico] at ht
    exact_mod_cast ht.trans (show n-(n-h) ≤ h by omega)
  unfold windowTheta
  rw [heq, mul_comm (log X),← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 2*Y/X) ?_).trans ?_)
  · intro q hq
    obtain ⟨hq₁,hq₂⟩ := mem_Ico.mp (mem_filter.mp hq).1
    have hq' : (n:ℝ) ≤ (q:ℝ)+h := by exact_mod_cast (show n ≤ q+h by omega)
    exact backward_log_variation hx hy hsmall (by linarith)
      ((Nat.cast_le.mpr hq₂.le).trans hnY)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

end Goldbach
