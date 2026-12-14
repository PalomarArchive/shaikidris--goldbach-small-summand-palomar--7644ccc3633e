module
public import GoldbachLimitHeadline
@[expose] public section
namespace GoldbachLimit
open Goldbach

/-- The paper's arbitrary-power choice has the required lower and strict
upper bounds. The chosen natural number is not restricted to 36. -/
theorem mean_power_choice (τ ν : ℝ) (hτ : 0 < τ) (hν : 0 < ν) :
    ∃ k : ℕ, 1 ≤ k ∧ τ ≤ (k:ℝ)*ν ∧ (k:ℝ)*ν < τ+ν := by
  let k := ⌈τ/ν⌉₊
  have hq : 0 < τ/ν := div_pos hτ hν
  have hk : 1 ≤ k := by
    dsimp [k]
    exact Nat.ceil_pos.mpr hq
  have hl : τ/ν ≤ (k:ℝ) := by
    dsimp [k]
    exact Nat.le_ceil _
  have hu : (k:ℝ) < τ/ν+1 := by
    dsimp [k]
    exact Nat.ceil_lt_add_one hq.le
  refine ⟨k,hk,?_,?_⟩
  · exact (div_le_iff₀ hν).mp hl
  · have h := mul_lt_mul_of_pos_right hu hν
    have heq : (τ/ν+1)*ν = τ+ν := by field_simp
    linarith

/-- At a chosen power, the off-diagonal term is no larger than the
mean-value diagonal term when the power reaches the height. -/
theorem mean_offdiag_le_diag (τ s ν : ℝ) (k : ℕ)
    (h : τ ≤ (k:ℝ)*ν) :
    τ+(1-2*s)*(k:ℝ)*ν ≤ 2*(1-s)*(k:ℝ)*ν := by nlinarith

/-- The short-polynomial argument for both heights, retaining the actual
arbitrary powers and explicit bounds supplied by the analytic estimates. -/
theorem small_nu_two_count_margin (s u d ν n m : ℝ)
    (hs : s < 1) (hν : 0 < ν) (hu : 0 < u) (hd : 0 < d)
    (hbudget : u+d+2*ν < 1)
    (hn : ∀ k : ℕ, 1 ≤ k → u ≤ (k:ℝ)*ν →
      n ≤ max (2*(1-s)*(k:ℝ)*ν) (u+(1-2*s)*(k:ℝ)*ν))
    (hm : ∀ k : ℕ, 1 ≤ k → d ≤ (k:ℝ)*ν →
      m ≤ max (2*(1-s)*(k:ℝ)*ν) (d+(1-2*s)*(k:ℝ)*ν)) :
    n+m < 2*(1-s) := by
  obtain ⟨ku,hku,hul,huu⟩ := mean_power_choice u ν hu hν
  obtain ⟨kd,hkd,hdl,hdu⟩ := mean_power_choice d ν hd hν
  have hn' := (hn ku hku hul).trans (max_le (le_refl _) (mean_offdiag_le_diag u s ν ku hul))
  have hm' := (hm kd hkd hdl).trans (max_le (le_refl _) (mean_offdiag_le_diag d s ν kd hdl))
  have hp : 0 < 1-s := by linarith
  have hsum : (ku:ℝ)*ν + (kd:ℝ)*ν < 1 := by linarith
  have hprod : 2*(1-s)*((ku:ℝ)*ν+(kd:ℝ)*ν) < 2*(1-s)*1 :=
    mul_lt_mul_of_pos_left hsum (by positivity)
  nlinarith

/-- The strict small-length margin for the paper's one-quarter local height. -/
theorem limiting_small_nu_margin (s u ν n m : ℝ)
    (hs : s < 1) (hν : 0 < ν) (hνmax : ν ≤ 1/50)
    (hu0 : (62:ℝ)/100 < u) (hu1 : u < 63/100)
    (hn : ∀ k : ℕ, 1 ≤ k → u ≤ (k:ℝ)*ν →
      n ≤ max (2*(1-s)*(k:ℝ)*ν) (u+(1-2*s)*(k:ℝ)*ν))
    (hm : ∀ k : ℕ, 1 ≤ k → (1:ℝ)/4 ≤ (k:ℝ)*ν →
      m ≤ max (2*(1-s)*(k:ℝ)*ν) ((1:ℝ)/4+(1-2*s)*(k:ℝ)*ν)) :
    n+m < 2*(1-s) := by
  apply small_nu_two_count_margin s u (1/4) ν n m hs hν (by linarith) (by norm_num) (by linarith) hn hm

#print axioms mean_power_choice
#print axioms mean_offdiag_le_diag
#print axioms small_nu_two_count_margin
#print axioms limiting_small_nu_margin
end GoldbachLimit
