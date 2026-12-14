module
public import SmallRadiusMomentSource
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Every smaller positive exponential cutoff is eventually below a block
length at least half the larger exponential scale. -/
theorem exponential_cutoff_below_interval (σ θ : ℝ) (hσ : 0 < σ) (hστ : σ < θ) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℕ,
      Real.exp (θ*L)/2 ≤ (Y:ℝ) → ⌈Real.exp (σ*L)⌉₊ ≤ Y := by
  have hδ : 0 < θ-σ := by linarith
  filter_upwards [eventually_ge_atTop (0:ℝ), eventually_ge_atTop (Real.log 4 / (θ-σ))] with L hL hLδ
  intro Y hY
  have hδL : Real.log 4 ≤ (θ-σ)*L := by
    have hh := (div_le_iff₀ hδ).mp hLδ
    nlinarith
  have hexp : (4:ℝ) ≤ Real.exp ((θ-σ)*L) := by
    have hh := Real.exp_le_exp.mpr hδL
    simpa only [Real.exp_log (by norm_num : (0:ℝ)<4)] using hh
  have hsmall : (1:ℝ) ≤ Real.exp (σ*L) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  have hsep : 4 * Real.exp (σ*L) ≤ Real.exp (θ*L) := by
    have hh := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (σ*L)).le
    have heq : Real.exp ((θ-σ)*L) * Real.exp (σ*L) = Real.exp (θ*L) := by
      rw [← Real.exp_add]
      congr 1 <;> ring
    rwa [heq] at hh
  have hceil : ((⌈Real.exp (σ*L)⌉₊:ℕ):ℝ) ≤ Real.exp (σ*L)+1 :=
    (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
  have hbound : ((⌈Real.exp (σ*L)⌉₊:ℕ):ℝ) ≤ Y := by linarith
  exact_mod_cast hbound

/-- All primes selected from a source interval satisfy the source-prime
hypothesis used in the conditioned moment theorem. -/
theorem source_interval_primes (X Y : ℕ) :
    ∀ p ∈ (Finset.Ioc X (X+Y)).filter Nat.Prime,
      p.Prime ∧ X ≤ p ∧ p ≤ X+Y := by
  intro p hp
  obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hp
  obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp hi
  exact ⟨hp,hl.le,hr⟩

/-- Rounding the source and block scales preserves the source hypotheses
for every fixed interval exponent between zero and one. -/
theorem rounded_exponential_source_conditions (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∀ᶠ L : ℝ in atTop,
      let X := ⌈Real.exp L⌉₊
      let Y := ⌊Real.exp (θ*L)⌋₊
      2 ≤ X ∧ Y ≤ X ∧ Real.log X ≤ L+1 ∧ Real.exp (θ*L)/2 ≤ (Y:ℝ) := by
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (Real.log 2 / θ)] with L hL hθL
  let X := ⌈Real.exp L⌉₊
  let Y := ⌊Real.exp (θ*L)⌋₊
  have hL0 : 0 ≤ L := by linarith
  have hθ0 : 0 ≤ θ*L := mul_nonneg hθ.le hL0
  have hexp1 : (1:ℝ) ≤ Real.exp L := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr hL0
  have hθlog : Real.log 2 ≤ θ*L := by
    have h := (div_le_iff₀ hθ).mp hθL
    nlinarith
  have he2 : (2:ℝ) ≤ Real.exp (θ*L) := by
    have h := Real.exp_le_exp.mpr hθlog
    simpa only [Real.exp_log (by norm_num : (0:ℝ)<2)] using h
  have hXlo : Real.exp L ≤ (X:ℝ) := Nat.le_ceil _
  have hXhi : (X:ℝ) ≤ Real.exp L + 1 := (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
  have hYlo : Real.exp (θ*L) < (Y:ℝ)+1 := Nat.lt_floor_add_one _
  have hYhi : (Y:ℝ) ≤ Real.exp (θ*L) := Nat.floor_le (Real.exp_pos _).le
  have hXtwo : 2 ≤ X := by
    have hh : (2:ℝ) ≤ X := by
      have h := Real.add_one_le_exp L
      linarith
    exact_mod_cast hh
  have hYL : (Y:ℝ) ≤ X := by
    have hh : Real.exp (θ*L) ≤ Real.exp L := Real.exp_le_exp.mpr (by nlinarith)
    linarith
  have hYnat : Y ≤ X := by exact_mod_cast hYL
  have hXpos : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hXbound : (X:ℝ) ≤ 2 * Real.exp L := by linarith
  have hlog := Real.log_le_log hXpos hXbound
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Real.exp_ne_zero _), Real.log_exp] at hlog
  have hlog2 : Real.log (2:ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  exact ⟨hXtwo,hYnat,by linarith,by linarith⟩

#print axioms rounded_exponential_source_conditions

#print axioms exponential_cutoff_below_interval
#print axioms source_interval_primes
end PrimeShifts
