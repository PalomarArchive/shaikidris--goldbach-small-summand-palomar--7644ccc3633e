module
public import Mathlib
@[expose] public section
namespace PrimeShifts
open Filter
open scoped Topology

/-- A strict gap of exponential exponents absorbs any fixed logarithmic
power and both integer roundings in a modulus cutoff. -/
theorem strict_exponent_absorbs_log_cutoff (σ ψ : ℝ) (B : ℕ)
    (hσ : 0 < σ) (hgap : σ < ψ) :
    ∀ᶠ L : ℝ in atTop,
      ⌈Real.exp (σ*L)⌉₊ ≤ ⌊Real.exp (ψ*L) / L^B⌋₊ := by
  have hd : 0 < ψ-σ := sub_pos.mpr hgap
  have hlim : Tendsto (fun L : ℝ => L^B * Real.exp (-(ψ-σ)*L)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (B:ℝ) (ψ-σ) hd
  have hsmall := hlim.eventually (eventually_lt_nhds (show (0:ℝ) < 1/4 by norm_num))
  filter_upwards [hsmall,eventually_ge_atTop (1:ℝ)] with L hs hL
  have hLpos : 0 < L := by linarith
  have hpow : 0 < L^B := pow_pos hLpos _
  have hE : 1 ≤ Real.exp (σ*L) := by
    simpa using Real.exp_le_exp.mpr (show (0:ℝ) ≤ σ*L by positivity)
  have hcancel : Real.exp (-(ψ-σ)*L)*Real.exp ((ψ-σ)*L) = 1 := by
    rw [← Real.exp_add, show -(ψ-σ)*L+(ψ-σ)*L = 0 by ring, Real.exp_zero]
  have hscale := mul_lt_mul_of_pos_right hs (Real.exp_pos ((ψ-σ)*L))
  have hbound : L^B ≤ (1/4:ℝ)*Real.exp ((ψ-σ)*L) := by nlinarith
  have hprod : Real.exp (σ*L)*Real.exp ((ψ-σ)*L) = Real.exp (ψ*L) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hmul := mul_le_mul_of_nonneg_left hbound (Real.exp_pos (σ*L)).le
  have hceil : ((⌈Real.exp (σ*L)⌉₊:ℕ):ℝ) ≤ 2*Real.exp (σ*L) := by
    have h := Nat.ceil_lt_add_one (Real.exp_pos (σ*L)).le
    linarith
  have htarget : ((⌈Real.exp (σ*L)⌉₊:ℕ):ℝ) ≤ Real.exp (ψ*L)/L^B := by
    apply (le_div_iff₀ hpow).2
    have hc := mul_le_mul_of_nonneg_right hceil hpow.le
    nlinarith [Real.exp_pos (ψ*L)]
  exact Nat.le_floor htarget

#print axioms strict_exponent_absorbs_log_cutoff
end PrimeShifts
