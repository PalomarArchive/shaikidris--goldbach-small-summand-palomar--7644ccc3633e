module
public import Goldbach.BackwardWindowGrid

@[expose] public section

/-! # Backwards averaging on the exact integer block -/

namespace Goldbach
open Real Finset PrimeShifts

/-- Transfer an energy estimate on a shifted integer grid, paying only for
the variation of the logarithm. Both endpoints are rounded before translating. -/
theorem backward_window_energy_transfer {X Y B : ℝ} (hx : 0 < X) (hy : 1 ≤ Y)
    (hsmall : 4*Y ≤ X) {h : ℕ} (hh : 0 < h) (hhY : (h:ℝ) ≤ Y)
    (hoff : h+1 ≤ ⌊X⌋₊) (w a : ℕ)
    (he : (∑ m ∈ Ioc (⌊X⌋₊-(h+1)) (⌊X+Y⌋₊-(h+1)),
        |windowTheta w a m h - (h:ℝ)/w.totient|^2) ≤ B) :
    (1 / Y) * (∑ n ∈ intBlock X Y,
        (log X / (h:ℝ) * (((Ico (n-h) n).filter
          (fun q => q.Prime ∧ q % w = a)).card:ℝ) - 1 / (w.totient:ℝ))^2)
      ≤ 2 * B / (Y * (h:ℝ)^2) + 16 * (Y/X)^2 := by
  have hy₀ : 0 < Y := by linarith
  have hh₀ : 0 < (h:ℝ) := Nat.cast_pos.mpr hh
  let E (m : ℕ) := |windowTheta w a m h - (h:ℝ)/w.totient|^2
  have hE : (∑ n ∈ intBlock X Y, E (n-(h+1))) ≤ B := by
    refine le_trans (le_of_eq ?_) he
    apply sum_nbij' (fun n => n-(h+1)) (fun m => m+(h+1))
    · intro n hn
      obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
      exact mem_Ioc.mpr (by omega)
    · intro m hm
      obtain ⟨hm₁,hm₂⟩ := mem_Ioc.mp hm
      exact mem_Ioc.mpr (by omega)
    · intro n hn
      obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
      omega
    · intro m _
      omega
    · intro n _
      rfl
  have hc : ((intBlock X Y).card:ℝ) ≤ 2*Y := by
    have ho := Nat.floor_mono (show X ≤ X+Y by linarith)
    unfold intBlock
    rw [Nat.card_Ioc,Nat.cast_sub ho]
    linarith [Nat.floor_le (show 0 ≤ X+Y by linarith),Nat.lt_floor_add_one X]
  refine le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (g := fun n => 2 * E (n-(h+1))/(h:ℝ)^2 + 2*(2*Y/X)^2) ?_)
    (by positivity)) ?_
  · intro n hn
    let c := (((Ico (n-h) n).filter (fun q => q.Prime ∧ q % w = a)).card:ℝ)
    let t := windowTheta w a (n-(h+1)) h
    have h₁ : |log X*c - t| ≤ h*(2*Y/X) :=
      backward_window_log_error hx hy₀.le hsmall hh hhY hn w a
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    rw [sq_abs] at h₂
    change (log X/(h:ℝ)*c - 1/(w.totient:ℝ))^2 ≤
      2*|t-(h:ℝ)/w.totient|^2/(h:ℝ)^2 + 2*(2*Y/X)^2
    rw [sq_abs,div_eq_mul_one_div (h:ℝ) (w.totient:ℝ)]
    generalize (1:ℝ) / w.totient = u
    generalize 2*Y/X = v at h₂ ⊢
    field_simp
    nlinarith only [h₂,sq_nonneg ((log X*c-t) - (t-(h:ℝ)*u))]
  rw [sum_add_distrib, ← sum_div,← mul_sum,sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ) ≤ 2))
      (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hc (by positivity))) (by positivity)).trans_eq ?_
  field_simp
  ring

end Goldbach
