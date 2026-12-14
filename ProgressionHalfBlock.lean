module
public import ProgressionVariableInterval
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- The right half of the manuscript block has a full positive exponential
length at every exponent strictly below θ. -/
theorem right_half_block_geometry (σ θ τ : ℝ) (hθ : θ ≤ 1) (hτ : τ < θ)
    (N : ℝ → ℕ) (hN : ∀ᶠ L : ℝ in atTop, (N L:ℝ) ≤ Real.exp (σ*L)) :
    ∀ᶠ L : ℝ in atTop,
      (N L:ℝ) ≤ Real.exp (σ*L) ∧
      1 ≤ (Real.exp L + Real.exp (θ*L)/2) + Real.exp (θ*L)/2 ∧
      (Real.exp L + Real.exp (θ*L)/2) + Real.exp (θ*L)/2 ≤ 2*Real.exp L ∧
      Real.exp (τ*L) ≤ Real.exp (θ*L)/2 := by
  have hgap : 0 < θ-τ := sub_pos.mpr hτ
  have hlim : Tendsto (fun L : ℝ => Real.exp ((θ-τ)*L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hgap).mpr tendsto_id)
  filter_upwards [hN,hlim.eventually_ge_atTop 2,eventually_ge_atTop (1:ℝ)] with L hN hfactor hL
  have hθL : θ*L ≤ L := by nlinarith
  have he : Real.exp (θ*L) ≤ Real.exp L := Real.exp_le_exp.mpr hθL
  have heone : (1:ℝ) ≤ Real.exp L := by
    simpa using Real.exp_le_exp.mpr (show (0:ℝ) ≤ L by linarith)
  have hp : 0 < Real.exp (τ*L) := Real.exp_pos _
  have heq : Real.exp (τ*L) * Real.exp ((θ-τ)*L) = Real.exp (θ*L) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hfactor' := mul_le_mul_of_nonneg_left hfactor hp.le
  refine ⟨hN,?_,?_,?_⟩ <;> nlinarith [Real.exp_pos (θ*L)]

/-- Thus the variable-interval transfer applies to right-half blocks,
conditional only on its von Mangoldt saving. -/
theorem right_half_prime_progression_saving_of_mangoldt
    (σ θ τ : ℝ) (hθ : θ ≤ 1) (hτ : τ < θ) (hmargin : σ + 1/2 < τ) (k : ℕ)
    (N : ℝ → ℕ) (hN : ∀ᶠ L : ℝ in atTop, (N L:ℝ) ≤ Real.exp (σ*L))
    (hMangoldt : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (N L),
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) /
        (Real.exp (θ*L)/2)) * L^k) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (N L),
        maxReducedProgressionError
          (primesInBlock (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2))
          (Real.exp (θ*L)/2) q) / (Real.exp (θ*L)/2)) * L^k) atTop (𝓝 0) :=
  prime_progression_saving_variable_interval σ τ hmargin k N
    (fun L => Real.exp L + Real.exp (θ*L)/2) (fun L => Real.exp (θ*L)/2)
    (right_half_block_geometry σ θ τ hθ hτ N hN) hMangoldt

#print axioms right_half_block_geometry
#print axioms right_half_prime_progression_saving_of_mangoldt
end PrimeShifts
