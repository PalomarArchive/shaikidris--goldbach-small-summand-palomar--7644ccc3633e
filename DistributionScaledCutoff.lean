module
public import DistributionRealLogLoss
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- The pure-power target cutoff is eventually below the logarithmically
reduced source cutoff at the common scale 2 exp L. -/
theorem target_cutoff_le_scaled_source (σ ψ B : ℝ)
    (hσ : 0 < σ) (hgap : σ < ψ) (hB : 0 ≤ B) :
    ∀ᶠ L : ℝ in atTop,
      ⌈Real.exp (σ*L)⌉₊ ≤
        ⌊(2*Real.exp L)^ψ / (Real.log (2*Real.exp L))^B⌋₊ := by
  let s := (σ+ψ)/2
  have hs : 0 < s := by dsimp [s]; linarith
  have hsψ : s < ψ := by dsimp [s]; linarith
  have hσs : σ < s := by dsimp [s]; linarith
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hshift : Tendsto (fun L : ℝ => L+Real.log 2) atTop atTop :=
    tendsto_atTop_mono (fun L => le_add_of_nonneg_right hlog2) tendsto_id
  have hevent := hshift.eventually (strict_exponent_absorbs_real_log_cutoff s ψ B hs hsψ hB)
  filter_upwards [hevent,eventually_ge_atTop (0:ℝ)] with L hcut hL
  have harg : σ*L ≤ s*(L+Real.log 2) := by nlinarith
  have hceil : ⌈Real.exp (σ*L)⌉₊ ≤ ⌈Real.exp (s*(L+Real.log 2))⌉₊ :=
    Nat.ceil_mono (Real.exp_le_exp.mpr harg)
  have hlog : Real.log (2*Real.exp L) = L+Real.log 2 := by
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Real.exp_ne_zero _), Real.log_exp]
    ring
  have hpow : (2*Real.exp L)^ψ = Real.exp (ψ*(L+Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by positivity : 0 < 2*Real.exp L), hlog]
    congr 1
    ring
  simpa only [hlog,hpow] using hceil.trans hcut

#print axioms target_cutoff_le_scaled_source
end PrimeShifts
