module
public import SmallRadiusMomentBigO
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- A positive cutoff exponent below two makes the ceiling cutoff satisfy
all logarithmic size conditions in the corrected 2L envelope. -/
theorem exponential_cutoff_log_conditions (σ : ℝ) (hσ : 0 < σ) (hσ2 : σ < 2) :
    ∀ᶠ L : ℝ in atTop,
      let K := ⌈Real.exp (σ*L)⌉₊
      2 ≤ K ∧ 1 ≤ Real.log K ∧ 1 ≤ 2*L ∧ Real.log K ≤ 2*L := by
  have hδ : 0 < 2-σ := by linarith
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (1/σ),
    eventually_ge_atTop (1/(2-σ))] with L hL hLσ hLδ
  let K := ⌈Real.exp (σ*L)⌉₊
  have hσL : 1 ≤ σ*L := by simpa only [mul_comm] using (div_le_iff₀ hσ).mp hLσ
  have hδL : 1 ≤ (2-σ)*L := by simpa only [mul_comm] using (div_le_iff₀ hδ).mp hLδ
  have he1 : Real.exp 1 ≤ Real.exp (σ*L) := Real.exp_le_exp.mpr hσL
  have hexp2 : (2:ℝ) ≤ Real.exp (σ*L) := by
    have h := Real.add_one_le_exp (1:ℝ)
    linarith
  have hceil : Real.exp (σ*L) ≤ (K:ℝ) := Nat.le_ceil _
  have hceilup : (K:ℝ) ≤ Real.exp (σ*L)+1 := (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
  have hK : 2 ≤ K := by exact_mod_cast hexp2.trans hceil
  have hKpos : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hloglow : 1 ≤ Real.log K := by
    have hh := Real.log_le_log (Real.exp_pos 1) (he1.trans hceil)
    simpa only [Real.log_exp] using hh
  have hKupper : (K:ℝ) ≤ 2 * Real.exp (σ*L) := by linarith
  have hlogupper := Real.log_le_log hKpos hKupper
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Real.exp_ne_zero _), Real.log_exp] at hlogupper
  have hlog2 : Real.log (2:ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  exact ⟨hK,hloglow,by linarith,by nlinarith⟩

#print axioms exponential_cutoff_log_conditions
end PrimeShifts
