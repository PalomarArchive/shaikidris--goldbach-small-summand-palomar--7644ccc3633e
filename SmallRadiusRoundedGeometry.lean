module
public import SmallRadiusIntervalLevel
public import SmallRadiusMomentMangoldt
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Rounded full-block geometry for the conditional Mangoldt transfer. -/
theorem rounded_full_block_transfer_geometry
    (σ σ₁ θ τ : ℝ) (hσ : 0 < σ) (hσσ : σ < σ₁)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ < 1) :
    ∀ᶠ L : ℝ in atTop,
      ((⌈Real.exp (σ*L)⌉₊:ℕ):ℝ) ≤ Real.exp (σ₁*L) ∧
      1 ≤ ((⌈Real.exp L⌉₊:ℕ):ℝ) + ((⌊Real.exp (θ*L)⌋₊:ℕ):ℝ) ∧
      ((⌈Real.exp L⌉₊:ℕ):ℝ) + ((⌊Real.exp (θ*L)⌋₊:ℕ):ℝ) ≤ 2*Real.exp L ∧
      Real.exp (τ*L) ≤ ((⌊Real.exp (θ*L)⌋₊:ℕ):ℝ) := by
  have h1 : 0 < σ₁-σ := by linarith
  have h2 : 0 < 1-θ := by linarith
  have h3 : 0 < θ-τ := by linarith
  have lim1 : Tendsto (fun L : ℝ => Real.exp ((σ₁-σ)*L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos h1).mpr tendsto_id)
  have lim2 : Tendsto (fun L : ℝ => Real.exp ((1-θ)*L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos h2).mpr tendsto_id)
  have lim3 : Tendsto (fun L : ℝ => Real.exp ((θ-τ)*L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos h3).mpr tendsto_id)
  filter_upwards [lim1.eventually_ge_atTop 2,lim2.eventually_ge_atTop 2,
    lim3.eventually_ge_atTop 2,eventually_ge_atTop (1:ℝ)] with L ha hb hc hL
  have hσexp : (1:ℝ) ≤ Real.exp (σ*L) := by
    simpa using Real.exp_le_exp.mpr (show (0:ℝ) ≤ σ*L by positivity)
  have hθexp : (1:ℝ) ≤ Real.exp (θ*L) := by
    simpa using Real.exp_le_exp.mpr (show (0:ℝ) ≤ θ*L by nlinarith)
  have hτexp : (1:ℝ) ≤ Real.exp (τ*L) := by
    simpa using Real.exp_le_exp.mpr (show (0:ℝ) ≤ τ*L by positivity)
  have hfactor1 : 2*Real.exp (σ*L) ≤ Real.exp (σ₁*L) := by
    have h := mul_le_mul_of_nonneg_left ha (Real.exp_pos (σ*L)).le
    have hid : Real.exp (σ*L)*Real.exp ((σ₁-σ)*L) = Real.exp (σ₁*L) := by rw [← Real.exp_add]; congr 1; ring
    nlinarith [hid]
  have hfactor2 : 2*Real.exp (θ*L) ≤ Real.exp L := by
    have h := mul_le_mul_of_nonneg_left hb (Real.exp_pos (θ*L)).le
    have hid : Real.exp (θ*L)*Real.exp ((1-θ)*L) = Real.exp L := by rw [← Real.exp_add]; congr 1; ring
    nlinarith [hid]
  have hfactor3 : 2*Real.exp (τ*L) ≤ Real.exp (θ*L) := by
    have h := mul_le_mul_of_nonneg_left hc (Real.exp_pos (τ*L)).le
    have hid : Real.exp (τ*L)*Real.exp ((θ-τ)*L) = Real.exp (θ*L) := by rw [← Real.exp_add]; congr 1; ring
    nlinarith [hid]
  have hceil : ((⌈Real.exp (σ*L)⌉₊:ℕ):ℝ) ≤ Real.exp (σ*L)+1 := (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
  have hXlo : Real.exp L ≤ ((⌈Real.exp L⌉₊:ℕ):ℝ) := Nat.le_ceil _
  have hXhi : ((⌈Real.exp L⌉₊:ℕ):ℝ) ≤ Real.exp L+1 := (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
  have hYlo : Real.exp (θ*L) < ((⌊Real.exp (θ*L)⌋₊:ℕ):ℝ)+1 := Nat.lt_floor_add_one _
  have hYhi : ((⌊Real.exp (θ*L)⌋₊:ℕ):ℝ) ≤ Real.exp (θ*L) := Nat.floor_le (Real.exp_pos _).le
  have hYnonneg : 0 ≤ ((⌊Real.exp (θ*L)⌋₊:ℕ):ℝ) := by positivity
  have hexpL : (1:ℝ) ≤ Real.exp L := by linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The rounded full-block prime discrepancy inherits a von Mangoldt
saving at the same fixed exponent. -/
theorem rounded_full_block_prime_saving
    (σ σ₁ θ τ : ℝ) (hσ : 0 < σ) (hσσ : σ < σ₁)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ < 1) (hmargin : σ₁+1/2 < τ) (k : ℕ)
    (hMangoldt : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ*L)⌉₊),
        maxMangoldtBlockError (⌈Real.exp L⌉₊:ℕ) (⌊Real.exp (θ*L)⌋₊:ℕ) q) /
          (⌊Real.exp (θ*L)⌋₊:ℕ)) * L^k) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ*L)⌉₊),
        maxReducedProgressionError (primesInBlock (⌈Real.exp L⌉₊:ℕ) (⌊Real.exp (θ*L)⌋₊:ℕ))
          (⌊Real.exp (θ*L)⌋₊:ℕ) q) / (⌊Real.exp (θ*L)⌋₊:ℕ)) * L^k) atTop (𝓝 0) := by
  exact prime_progression_saving_variable_interval σ₁ τ hmargin k
    (fun L => ⌈Real.exp (σ*L)⌉₊) (fun L => (⌈Real.exp L⌉₊:ℕ))
    (fun L => (⌊Real.exp (θ*L)⌋₊:ℕ))
    (rounded_full_block_transfer_geometry σ σ₁ θ τ hσ hσσ hτ hτθ hθ) hMangoldt

#print axioms rounded_full_block_prime_saving
#print axioms rounded_full_block_transfer_geometry
end PrimeShifts
