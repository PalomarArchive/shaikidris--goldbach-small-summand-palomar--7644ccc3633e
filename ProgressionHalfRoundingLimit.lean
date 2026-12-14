module
public import ProgressionHalfRoundingError
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- Maximal von Mangoldt discrepancy is nonnegative, including for q=0. -/
theorem max_mangoldt_block_error_nonneg (X Y : ℝ) (q : ℕ) :
    0 ≤ maxMangoldtBlockError X Y q := by
  classical
  unfold maxMangoldtBlockError
  have hh := Finset.le_sup' (f := fun a : ℕ =>
    if a < q ∧ a.Coprime q then |mangoldtBlockResidue X Y q a - Y/q.totient| else 0)
    (Finset.mem_insert_self 0 (range q))
  split_ifs at hh
  · exact (abs_nonneg _).trans hh
  · exact hh

/-- The modulus-count rounding cost is negligible compared with rounded
right-half length, even after any fixed logarithmic power. -/
theorem rounded_half_modulus_cost_tendsto_zero
    (σ θ τ : ℝ) (hθ : θ ≤ 1) (hτ0 : 0 < τ) (hτ : τ < θ)
    (hmargin : σ + 1/2 < τ) (k : ℕ)
    (N : ℝ → ℕ) (hN : ∀ᶠ L : ℝ in atTop, (N L:ℝ) ≤ Real.exp (σ*L)) :
    Tendsto (fun L : ℝ => ((N L:ℝ) / (rightHalfLength θ L:ℝ)) * L^k) atTop (𝓝 0) := by
  let δ : ℝ := τ-σ
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlim : Tendsto (fun L : ℝ => L^k * Real.exp (-δ*L)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) δ hδ
  have hgeom := rounded_right_half_geometry σ θ τ hθ hτ0 hτ N hN
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    exact mul_nonneg (div_nonneg (by positivity) (by positivity)) (pow_nonneg hL _)
  · filter_upwards [hgeom,eventually_ge_atTop (1:ℝ)] with L hg hL
    have hden : 0 < (rightHalfLength θ L:ℝ) := (Real.exp_pos _).trans_le hg.2.2.2
    have hratio : (N L:ℝ) / (rightHalfLength θ L:ℝ) ≤ Real.exp (σ*L) / Real.exp (τ*L) := by
      apply div_le_div₀ (Real.exp_pos _).le hg.1 (Real.exp_pos _) hg.2.2.2
    have hh := mul_le_mul_of_nonneg_right hratio (pow_nonneg (by linarith : 0 ≤ L) k)
    refine hh.trans_eq ?_
    have heq : Real.exp (σ*L) / Real.exp (τ*L) = Real.exp (-δ*L) := by
      rw [← Real.exp_sub]
      congr 1
      dsimp [δ]
      ring
    rw [heq]
    ring

/-- A von Mangoldt saving for the real right half transfers to the rounded
right half, including both the numerator and normalization changes. -/
theorem rounded_half_mangoldt_saving_of_real
    (σ θ τ : ℝ) (hθ : θ ≤ 1) (hτ0 : 0 < τ) (hτ : τ < θ)
    (hmargin : σ + 1/2 < τ) (k : ℕ)
    (N : ℝ → ℕ) (hN : ∀ᶠ L : ℝ in atTop, (N L:ℝ) ≤ Real.exp (σ*L))
    (hReal : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (N L),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
          (Real.exp (θ*L)/2)) * L^k) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (N L),
        maxMangoldtBlockError (rightHalfStart θ L) (rightHalfLength θ L) q) /
          (rightHalfLength θ L:ℝ)) * L^k) atTop (𝓝 0) := by
  have hθpos : 0 < θ := lt_trans hτ0 hτ
  have hexp : Tendsto (fun L : ℝ => Real.exp (θ*L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hθpos).mpr tendsto_id)
  have hgeom := rounded_right_half_geometry σ θ τ hθ hτ0 hτ N hN
  have hcost := rounded_half_modulus_cost_tendsto_zero σ θ τ hθ hτ0 hτ hmargin k N hN
  have hupper := (hReal.const_mul 2).add hcost
  simp only [mul_zero, zero_add] at hupper
  apply squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    apply mul_nonneg
    · apply div_nonneg ?_ (by positivity)
      exact Finset.sum_nonneg (fun q hq => max_mangoldt_block_error_nonneg _ _ _)
    · exact pow_nonneg hL _
  · filter_upwards [hgeom,hexp.eventually_ge_atTop 4,eventually_ge_atTop (1:ℝ)] with L hg he hL
    let S : ℝ := ∑ q ∈ squarefreeCorrelationModuli (N L),
      maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q
    have hS : 0 ≤ S := Finset.sum_nonneg (fun q hq => max_mangoldt_block_error_nonneg _ _ _)
    have hlen := right_half_length_rounding_error θ L
    have hden : 0 < (rightHalfLength θ L:ℝ) := (Real.exp_pos _).trans_le hg.2.2.2
    have hreal : 0 < Real.exp (θ*L)/2 := by positivity
    have hcompare : Real.exp (θ*L)/2 / 2 ≤ (rightHalfLength θ L:ℝ) := by
      have hh := (abs_le.mp hlen).1
      linarith
    have hrat : S / (rightHalfLength θ L:ℝ) ≤ 2 * (S / (Real.exp (θ*L)/2)) := by
      have hh := div_le_div_of_nonneg_left hS (by positivity : 0 < Real.exp (θ*L)/2/2) hcompare
      convert hh using 1; ring
    have hcard : ((squarefreeCorrelationModuli (N L)).card:ℝ) ≤ N L := by
      exact_mod_cast squarefree_correlation_moduli_card_le (N L)
    have hsum := rounded_half_mangoldt_sum_le_real θ L (N L)
    have hbound : (∑ q ∈ squarefreeCorrelationModuli (N L),
        maxMangoldtBlockError (rightHalfStart θ L) (rightHalfLength θ L) q) ≤ S + N L := by
      linarith
    have hnorm := div_le_div_of_nonneg_right hbound hden.le
    have hnorm' : (∑ q ∈ squarefreeCorrelationModuli (N L),
        maxMangoldtBlockError (rightHalfStart θ L) (rightHalfLength θ L) q) /
          (rightHalfLength θ L:ℝ) ≤ 2 * (S / (Real.exp (θ*L)/2)) + (N L:ℝ)/(rightHalfLength θ L:ℝ) := by
      rw [add_div] at hnorm
      linarith
    have hh := mul_le_mul_of_nonneg_right hnorm' (pow_nonneg (by linarith : 0 ≤ L) k)
    dsimp [S] at hh
    simpa only [add_mul, mul_assoc] using hh

#print axioms rounded_half_mangoldt_saving_of_real
#print axioms max_mangoldt_block_error_nonneg
#print axioms rounded_half_modulus_cost_tendsto_zero
end PrimeShifts
