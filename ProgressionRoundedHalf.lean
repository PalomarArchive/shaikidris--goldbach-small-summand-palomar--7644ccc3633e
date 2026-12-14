module
public import ProgressionHalfBlock
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

noncomputable def rightHalfStart (θ L : ℝ) : ℕ := ⌊Real.exp L + Real.exp (θ*L)/2⌋₊
noncomputable def rightHalfEnd (θ L : ℝ) : ℕ := ⌊Real.exp L + Real.exp (θ*L)⌋₊
noncomputable def rightHalfLength (θ L : ℝ) : ℕ := rightHalfEnd θ L - rightHalfStart θ L

/-- Rounding both endpoints costs at most one in interval length. -/
theorem rounded_right_half_geometry (σ θ τ : ℝ) (hθ : θ ≤ 1) (hτ0 : 0 < τ) (hτ : τ < θ)
    (N : ℝ → ℕ) (hN : ∀ᶠ L : ℝ in atTop, (N L:ℝ) ≤ Real.exp (σ*L)) :
    ∀ᶠ L : ℝ in atTop,
      (N L:ℝ) ≤ Real.exp (σ*L) ∧
      1 ≤ (rightHalfStart θ L:ℝ) + (rightHalfLength θ L:ℝ) ∧
      (rightHalfStart θ L:ℝ) + (rightHalfLength θ L:ℝ) ≤ 2*Real.exp L ∧
      Real.exp (τ*L) ≤ (rightHalfLength θ L:ℝ) := by
  have hgap : 0 < θ-τ := sub_pos.mpr hτ
  have hlim : Tendsto (fun L : ℝ => Real.exp ((θ-τ)*L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hgap).mpr tendsto_id)
  filter_upwards [hN,hlim.eventually_ge_atTop 4,eventually_ge_atTop (1:ℝ)] with L hN hfactor hL
  let A : ℝ := Real.exp L + Real.exp (θ*L)/2
  let B : ℝ := Real.exp L + Real.exp (θ*L)
  have hAB : A ≤ B := by dsimp [A,B]; have := Real.exp_pos (θ*L); linarith
  have hfloor : ⌊A⌋₊ ≤ ⌊B⌋₊ := Nat.floor_le_floor hAB
  have hcast : ((⌊B⌋₊ - ⌊A⌋₊:ℕ):ℝ) = (⌊B⌋₊:ℝ) - (⌊A⌋₊:ℝ) := by
    exact Nat.cast_sub hfloor
  have hA : (⌊A⌋₊:ℝ) ≤ A := Nat.floor_le (by dsimp [A]; positivity)
  have hB : (⌊B⌋₊:ℝ) ≤ B := Nat.floor_le (by dsimp [B]; positivity)
  have hB' := Nat.lt_floor_add_one B
  have hθL : θ*L ≤ L := by nlinarith
  have he : Real.exp (θ*L) ≤ Real.exp L := Real.exp_le_exp.mpr hθL
  have heone : (2:ℝ) ≤ Real.exp L := by
    have hh := Real.add_one_le_exp L
    linarith
  have hτone : (1:ℝ) ≤ Real.exp (τ*L) := by
    simpa using Real.exp_le_exp.mpr (show (0:ℝ) ≤ τ*L by positivity)
  have heq : Real.exp (τ*L) * Real.exp ((θ-τ)*L) = Real.exp (θ*L) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hfactor' := mul_le_mul_of_nonneg_left hfactor (Real.exp_pos (τ*L)).le
  dsimp [rightHalfStart,rightHalfEnd,rightHalfLength]
  change (N L:ℝ) ≤ Real.exp (σ*L) ∧ 1 ≤ (⌊A⌋₊:ℝ) + ((⌊B⌋₊-⌊A⌋₊:ℕ):ℝ) ∧
    (⌊A⌋₊:ℝ) + ((⌊B⌋₊-⌊A⌋₊:ℕ):ℝ) ≤ 2*Real.exp L ∧
    Real.exp (τ*L) ≤ ((⌊B⌋₊-⌊A⌋₊:ℕ):ℝ)
  rw [hcast]
  dsimp [A,B] at hA hB hB'
  refine ⟨hN,?_,?_,?_⟩ <;> nlinarith [Real.exp_pos (θ*L)]

/-- The progression transfer applies to the actual integer-rounded right
half, conditional on the corresponding von Mangoldt distribution saving. -/
theorem rounded_right_half_prime_saving_of_mangoldt
    (σ θ τ : ℝ) (hθ : θ ≤ 1) (hτ0 : 0 < τ) (hτ : τ < θ)
    (hmargin : σ + 1/2 < τ) (k : ℕ)
    (N : ℝ → ℕ) (hN : ∀ᶠ L : ℝ in atTop, (N L:ℝ) ≤ Real.exp (σ*L))
    (hMangoldt : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (N L),
        maxMangoldtBlockError (rightHalfStart θ L) (rightHalfLength θ L) q) /
        (rightHalfLength θ L:ℝ)) * L^k) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (N L),
        maxReducedProgressionError
          (primesInBlock (rightHalfStart θ L) (rightHalfLength θ L))
          (rightHalfLength θ L) q) / (rightHalfLength θ L:ℝ)) * L^k) atTop (𝓝 0) :=
  prime_progression_saving_variable_interval σ τ hmargin k N
    (fun L => (rightHalfStart θ L:ℝ)) (fun L => (rightHalfLength θ L:ℝ))
    (rounded_right_half_geometry σ θ τ hθ hτ0 hτ N hN) hMangoldt

#print axioms rounded_right_half_prime_saving_of_mangoldt
#print axioms rounded_right_half_geometry
end PrimeShifts
