module
public import PrimeWindowCost
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! # Normalized cost on every three-quarter block -/

namespace Goldbach
open Real PrimeShifts Filter
open scoped Topology

noncomputable def backwardWindowRate (η X : ℝ) :=
  (log X)^2 / X^(1/12:ℝ) + 8 * ((log X)^4 / X^(2*η-2/3))

theorem backward_window_rate_limit {η : ℝ} (hη : 1/3 < η) :
    Tendsto (backwardWindowRate η) atTop (𝓝 0) := by
  have h (N : ℕ) {d : ℝ} (hd : 0 < d) :
      Tendsto (fun X : ℝ => (log X)^N/X^d) atTop (𝓝 0) := by
    simpa only [rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop (N:ℝ) hd).tendsto_div_nhds_zero
  unfold backwardWindowRate
  simpa only [mul_zero,add_zero] using
    (h 2 (by norm_num : (0:ℝ)<1/12)).add
      ((h 4 (show (0:ℝ)<2*η-2/3 by linarith)).const_mul 8)

theorem backward_window_cost_bound {X U η : ℝ} (hu : 1 ≤ U) (hux : U ≤ X)
    {l r h : ℕ} (hlen : ((r-l:ℕ):ℝ) ≤ 2*X^(3/4:ℝ))
    (hh : X^η / 2 ≤ (h:ℝ)) :
    windowCost U l r h ≤ (X^(3/4:ℝ) * (h:ℝ)^2) * backwardWindowRate η X := by
  have hu₀ := zero_lt_one.trans_le hu
  have hx := hu₀.trans_le hux
  have hl := log_le_log hu₀ hux
  have hl₀ := log_nonneg hu
  have hL := pow_le_pow_left₀ hl₀ hl 2
  have h₁ : windowHeight U ≤ X^(2/3:ℝ) := rpow_le_rpow hu₀.le hux (by norm_num)
  have h₂ : windowRemainder U ^ 2 ≤ X^(2/3:ℝ) * (log X)^4 := calc
    _ ≤ (X^(1/3:ℝ) * log X ^ 2)^2 := pow_le_pow_left₀
      (by positivity)
      (mul_le_mul (rpow_le_rpow hu₀.le hux (by norm_num)) hL (sq_nonneg _) (by positivity)) _
    _ = _ := by
      rw [mul_pow,← rpow_mul_natCast hx.le,show (1/3:ℝ)*(↑(2:ℕ):ℝ)=2/3 by norm_num]
      ring
  have h₃ : X^(2/3:ℝ) * X^(1/12:ℝ) = X^(3/4:ℝ) := by
    rw [← rpow_add hx]; norm_num
  have h₄ : X^(2/3:ℝ) * X^(2*η-2/3) = (X^η)^2 := by
    rw [← rpow_add hx,← rpow_mul_natCast hx.le]
    congr 1
    push_cast
    ring
  unfold windowCost backwardWindowRate
  rw [mul_add]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (sq_nonneg (h:ℝ))) hL
      (sq_nonneg _) (by positivity)).trans_eq ?_
    rw [← h₃]
    field_simp
  refine (mul_le_mul hlen h₂ (sq_nonneg _) (by positivity)).trans ?_
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ = 2*X^(3/4:ℝ) * (X^(2/3:ℝ)*X^(2*η-2/3)) * (log X)^4 := by ring
    _ ≤ 2*X^(3/4:ℝ) * (2*(h:ℝ))^2 * (log X)^4 := by
      rw [h₄]
      gcongr
      linarith
    _ = _ := by ring

end Goldbach
