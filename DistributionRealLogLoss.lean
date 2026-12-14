module
public import DistributionLogLoss
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- A fixed nonnegative real logarithmic-loss exponent is absorbed by a
strict exponent gap, including rounding of both modulus cutoffs. -/
theorem strict_exponent_absorbs_real_log_cutoff (σ ψ B : ℝ)
    (hσ : 0 < σ) (hgap : σ < ψ) (hB : 0 ≤ B) :
    ∀ᶠ L : ℝ in atTop,
      ⌈Real.exp (σ*L)⌉₊ ≤ ⌊Real.exp (ψ*L) / L^B⌋₊ := by
  let k := ⌈B⌉₊
  have hk : B ≤ (k:ℝ) := Nat.le_ceil B
  filter_upwards [strict_exponent_absorbs_log_cutoff σ ψ k hσ hgap,
    eventually_ge_atTop (1:ℝ)] with L hcut hL
  have hpow : L^B ≤ L^k := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hL hk
  have hpB : 0 < L^B := Real.rpow_pos_of_pos (by linarith) B
  have hdiv : Real.exp (ψ*L) / L^k ≤ Real.exp (ψ*L) / L^B :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le hpB hpow
  exact hcut.trans (Nat.floor_mono hdiv)

/-- A source estimate summed over every modulus up to the logarithmic-loss
cutoff controls any nonnegative sub-sum over squarefree moduli at the
smaller pure-power cutoff. -/
theorem squarefree_sum_of_log_loss_sum (σ ψ B : ℝ) (hσ : 0 < σ)
    (hgap : σ < ψ) (hB : 0 ≤ B) (f : ℝ → ℕ → ℝ) (R : ℝ → ℝ)
    (hf : ∀ L q, 0 ≤ f L q)
    (hsource : ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ Finset.Icc 1 ⌊Real.exp (ψ*L) / L^B⌋₊, f L q) ≤ R L) :
    ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ (Finset.Icc 1 ⌈Real.exp (σ*L)⌉₊).filter Squarefree, f L q) ≤ R L := by
  filter_upwards [strict_exponent_absorbs_real_log_cutoff σ ψ B hσ hgap hB,hsource] with L hcut hbound
  have hsub : (Finset.Icc 1 ⌈Real.exp (σ*L)⌉₊).filter Squarefree ⊆
      Finset.Icc 1 ⌊Real.exp (ψ*L) / L^B⌋₊ := by
    intro q hq
    obtain ⟨hq,_⟩ := Finset.mem_filter.mp hq
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hq
    exact Finset.mem_Icc.mpr ⟨hlo,hhi.trans hcut⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hf L q)).trans hbound

#print axioms strict_exponent_absorbs_real_log_cutoff
#print axioms squarefree_sum_of_log_loss_sum
end PrimeShifts
