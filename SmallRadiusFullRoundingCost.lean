module
public import SmallRadiusFullRoundingError
public import SmallRadiusRoundedGeometryEndpoint
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- The logarithmic boundary weight grows at most linearly in the scale. -/
theorem rounded_full_boundary_weight_linear (θ : ℝ) (hθ : θ ≤ 1) :
    ∀ᶠ L : ℝ in atTop,
      4 * Real.log ((max (roundedFullX L + roundedFullY θ L)
        ⌊Real.exp L + Real.exp (θ*L)⌋₊ : ℕ) + 1) + 1 ≤ 13*L := by
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  have he : 1 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hY : Real.exp (θ*L) ≤ Real.exp L := Real.exp_le_exp.mpr (by nlinarith)
  have hceil := (Nat.ceil_lt_add_one (Real.exp_pos L).le).le
  have hfloor := Nat.floor_le (Real.exp_pos (θ*L)).le
  have hfloor2 := Nat.floor_le (show 0 ≤ Real.exp L + Real.exp (θ*L) by positivity)
  have hbound : ((max (roundedFullX L + roundedFullY θ L)
      ⌊Real.exp L + Real.exp (θ*L)⌋₊ : ℕ):ℝ)+1 ≤ 4*Real.exp L := by
    rw [Nat.cast_max, Nat.cast_add]
    dsimp [roundedFullX,roundedFullY]
    apply add_le_of_le_sub_right
    apply max_le <;> linarith
  have hexp2 : (4:ℝ) ≤ Real.exp 2 := by
    have h1 := Real.add_one_le_exp (1:ℝ)
    have hi : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hbound2 : ((max (roundedFullX L + roundedFullY θ L)
      ⌊Real.exp L + Real.exp (θ*L)⌋₊ : ℕ):ℝ)+1 ≤ Real.exp (L+2) := by
    have heq : Real.exp (L+2) = Real.exp L * Real.exp 2 := Real.exp_add L 2
    nlinarith [Real.exp_pos L]
  have hpos : (0:ℝ) < ((max (roundedFullX L + roundedFullY θ L)
      ⌊Real.exp L + Real.exp (θ*L)⌋₊ : ℕ):ℝ)+1 := by positivity
  have hlog := Real.log_le_log hpos hbound2
  rw [Real.log_exp] at hlog
  linarith

/-- At every fixed power, the number of rounded moduli divided by the
rounded block length tends to zero under the positive exponent margin. -/
theorem rounded_full_modulus_cost_tendsto_zero
    (σ σ₁ θ τ : ℝ) (hσ : 0 < σ) (hσσ : σ < σ₁)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1) (hmargin : σ₁ < τ) (k : ℕ) :
    Tendsto (fun L : ℝ => ((⌈Real.exp (σ*L)⌉₊:ℝ) / (roundedFullY θ L:ℝ)) * L^k) atTop (𝓝 0) := by
  let δ : ℝ := τ-σ₁
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlim : Tendsto (fun L : ℝ => L^k * Real.exp (-δ*L)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) δ hδ
  have hgeom := rounded_full_block_transfer_geometry_le_one σ σ₁ θ τ hσ hσσ hτ hτθ hθ
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    exact mul_nonneg (div_nonneg (by positivity) (by positivity)) (pow_nonneg hL _)
  · filter_upwards [hgeom,eventually_ge_atTop (1:ℝ)] with L hg hL
    have hratio : ((⌈Real.exp (σ*L)⌉₊:ℕ):ℝ) / (roundedFullY θ L:ℝ) ≤ Real.exp (σ₁*L) / Real.exp (τ*L) := by
      apply div_le_div₀ (Real.exp_pos _).le hg.1 (Real.exp_pos _) hg.2.2.2
    have hh := mul_le_mul_of_nonneg_right hratio (pow_nonneg (by linarith : 0 ≤ L) k)
    refine hh.trans_eq ?_
    have heq : Real.exp (σ₁*L) / Real.exp (τ*L) = Real.exp (-δ*L) := by
      rw [← Real.exp_sub]
      congr 1
      dsimp [δ]
      ring
    rw [heq]
    ring

#print axioms rounded_full_boundary_weight_linear
#print axioms rounded_full_modulus_cost_tendsto_zero
end PrimeShifts
