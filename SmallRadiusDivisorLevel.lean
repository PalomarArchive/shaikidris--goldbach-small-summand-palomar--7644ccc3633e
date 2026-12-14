module
public import SmallRadiusMomentNatural
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- A ceiling of the one-factor divisor scale lies above exp(ρL), while its
square fits below every fixed exponent σ>2ρ. -/
theorem rounded_divisor_level_bounds (ρ σ : ℝ) (hρ : 0 < ρ) (hgap : ρ+ρ < σ) :
    ∀ᶠ L : ℝ in atTop,
      let N := ⌈Real.exp (ρ*L)⌉₊
      Real.exp (ρ*L) ≤ (N:ℝ) ∧
      Real.exp ((ρ+ρ)*L) ≤ ((N*N:ℕ):ℝ) ∧
      ((N*N:ℕ):ℝ) ≤ Real.exp (σ*L) := by
  have hδ : 0 < σ-(ρ+ρ) := by linarith
  filter_upwards [eventually_ge_atTop (0:ℝ),
    eventually_ge_atTop (Real.log 4 / (σ-(ρ+ρ)))] with L hL hthreshold
  let N := ⌈Real.exp (ρ*L)⌉₊
  have he1 : 1 ≤ Real.exp (ρ*L) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg hρ.le hL)
  have hlo : Real.exp (ρ*L) ≤ (N:ℝ) := Nat.le_ceil _
  have hhi : (N:ℝ) ≤ Real.exp (ρ*L)+1 := (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
  have hhi2 : (N:ℝ) ≤ 2*Real.exp (ρ*L) := by linarith
  have hδL : Real.log 4 ≤ (σ-(ρ+ρ))*L := by
    have hh := (div_le_iff₀ hδ).mp hthreshold
    nlinarith
  have hδexp : (4:ℝ) ≤ Real.exp ((σ-(ρ+ρ))*L) := by
    have hh := Real.exp_le_exp.mpr hδL
    simpa only [Real.exp_log (by norm_num : (0:ℝ)<4)] using hh
  have hexpsq : Real.exp ((ρ+ρ)*L) = (Real.exp (ρ*L))^2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1 <;> ring
  have hexpσ : Real.exp ((σ-(ρ+ρ))*L) * Real.exp ((ρ+ρ)*L) = Real.exp (σ*L) := by
    rw [← Real.exp_add]
    congr 1 <;> ring
  refine ⟨hlo,?_,?_⟩
  · rw [hexpsq]
    simpa only [Nat.cast_mul, pow_two] using (pow_le_pow_left₀ (Real.exp_pos _).le hlo 2)
  · have hN0 : 0 ≤ (N:ℝ) := by positivity
    have hsquare := pow_le_pow_left₀ hN0 hhi2 2
    have hscale := mul_le_mul_of_nonneg_right hδexp (Real.exp_pos ((ρ+ρ)*L)).le
    rw [hexpσ] at hscale
    rw [hexpsq] at hscale
    push_cast
    nlinarith

/-- With σ<1, every prime in the rounded source interval is above the
combined divisor cutoff, and shifts of radius at most L² cannot hit zero. -/
theorem rounded_divisor_source_conditions (ρ σ θ : ℝ) (hρ : 0 < ρ)
    (hgap : ρ+ρ < σ) (hσ : σ < 1) :
    ∀ᶠ L : ℝ in atTop, ∀ (D : ℤ) (J : Finset ℤ),
      (D:ℝ) ≤ L^2 → (∀ a ∈ J, |a| ≤ D) →
      let X := ⌈Real.exp L⌉₊
      let Y := ⌊Real.exp (θ*L)⌋₊
      let N := ⌈Real.exp (ρ*L)⌉₊
      ∀ p ∈ (Finset.Ioc X (X+Y)).filter Nat.Prime,
        p.Prime ∧ N*N < p ∧ ∀ a ∈ J, (p:ℤ)+a ≠ 0 := by
  filter_upwards [rounded_divisor_level_bounds ρ σ hρ hgap,
    (Real.tendsto_exp_div_pow_atTop 2).eventually_gt_atTop 1,
    eventually_ge_atTop (1:ℝ)] with L hn hexp hL
  intro D J hD hJ X Y N p hp
  obtain ⟨hi,hprime⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpX,_⟩ := Finset.mem_Ioc.mp hi
  obtain ⟨_,_,hN⟩ := hn
  have hX : Real.exp L ≤ (X:ℝ) := Nat.le_ceil _
  have hNL : ((N*N:ℕ):ℝ) ≤ Real.exp L := by
    exact hN.trans (Real.exp_le_exp.mpr (by nlinarith))
  have hNp : N*N < p := by
    have hXX : ((N*N:ℕ):ℝ) < p := lt_of_le_of_lt (hNL.trans hX) (by exact_mod_cast hpX)
    exact_mod_cast hXX
  have hLpos : 0 < L := by linarith
  have hLsq : L^2 < Real.exp L := by
    have hh := (lt_div_iff₀ (sq_pos_of_pos hLpos)).mp hexp
    simpa using hh
  refine ⟨hprime,hNp,?_⟩
  intro a ha
  have hDp : (D:ℝ) < p := lt_of_le_of_lt (hD.trans hLsq.le) (lt_of_le_of_lt hX (by exact_mod_cast hpX))
  have hDpInt : D < (p:ℤ) := by exact_mod_cast hDp
  have ha := (abs_le.mp (hJ a ha)).1
  omega

#print axioms rounded_divisor_source_conditions

#print axioms rounded_divisor_level_bounds
end PrimeShifts
