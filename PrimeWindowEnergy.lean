module
public import PrimeWindowZeroIntegral
public import PrimeWindowLogGrid

@[expose] public section

/-! # Summing the increments before taking absolute values over zeros -/

namespace PrimeShifts
open Finset Real FermatRank

/-- The right side has no factor equal to the number of starting points.
Each complex exponent occurs once per index, including repeated zeros. -/
theorem exists_window_zero_mean_square :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} (s : Finset ι) (z : ι → ℂ),
      (∀ i ∈ s, (z i).re = 1/2) →
      ∀ (X : ℝ) (l r H : ℕ), 0 < X → l ≤ r → 0 < H →
        X ≤ (l:ℝ)+1 → ((r+H:ℕ):ℝ) ≤ 2*X →
        (∑ n ∈ Ioc l r, ‖windowZeroSum s z (n+H) - windowZeroSum s z n‖^2) ≤
          C * (H:ℝ)^2 * windowZeroEnergy s z := by
  obtain ⟨K,hK,hb⟩ := exists_fermat_gaussian_exponentialSum_sq_le_unit_energy
  refine ⟨exp 1*K,by positivity,?_⟩
  intro ι s z hz X l r H hx hl hh hlo hhi
  let a := fun i => (X:ℂ)^(z i)
  let f := fermatExponentialSum s z a
  have hf : Continuous f := by
    unfold f fermatExponentialSum
    fun_prop
  have ha (i : ι) (hi : i ∈ s) : ‖a i‖ ≤ √X * 1 := by
    rw [show a i = (X:ℂ)^(z i) from rfl, Complex.norm_cpow_eq_rpow_re_of_pos hx,
      hz i hi,sqrt_eq_rpow,mul_one]
  have hG := hb s z a (fun _ => 1) (√X) (sqrt_nonneg _) (by intros; norm_num)
    (fun i hi => by rw [hz i hi]; norm_num) ha
  simp only [sq_sqrt hx.le,mul_one] at hG
  have ht := window_log_grid_integral_le f hf (integrable_gaussian_exponentialSum_sq s z a)
    X l r H hx hl hh hlo hhi
  refine le_trans (le_of_eq ?_) (ht.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg H)) (by positivity)).trans_eq ?_))
  · apply sum_congr rfl
    intro n hn
    have hn' := (Nat.zero_le l).trans_lt (mem_Ioc.mp hn).1
    rw [window_zero_log_integral s z hz hx n (n+H) hn' (by omega)]
  · unfold windowZeroEnergy
    field_simp

end PrimeShifts
