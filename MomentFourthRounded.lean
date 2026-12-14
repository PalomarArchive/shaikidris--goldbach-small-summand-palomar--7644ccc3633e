module
public import MomentFourthRadius
public import SmallRadiusDivisorLevel
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The rounded divisor level has a four-fold product below any exponent
strictly larger than 4ρ. -/
theorem rounded_four_divisor_level_bounds (ρ σ : ℝ) (hρ : 0 < ρ)
    (hgap : (ρ+ρ)+(ρ+ρ) < σ) :
    ∀ᶠ L : ℝ in atTop,
      let N := ⌈Real.exp (ρ*L)⌉₊
      Real.exp (ρ*L) ≤ (N:ℝ) ∧
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ ((N^4:ℕ):ℝ) ∧
      ((N^4:ℕ):ℝ) ≤ Real.exp (σ*L) := by
  have hhalf : ρ+ρ < σ/2 := by linarith
  filter_upwards [rounded_divisor_level_bounds ρ (σ/2) hρ hhalf] with L h
  let N := ⌈Real.exp (ρ*L)⌉₊
  obtain ⟨hlo,_,hupper⟩ := h
  refine ⟨hlo,fourth_cutoff_of_single ρ L N hlo,?_⟩
  have hsq := pow_le_pow_left₀ (show (0:ℝ) ≤ ((N*N:ℕ):ℝ) by positivity) hupper 2
  have hexp : (Real.exp ((σ/2)*L))^2 = Real.exp (σ*L) := by
    rw [pow_two, ← Real.exp_add]
    congr 1 <;> ring
  rw [hexp] at hsq
  convert hsq using 1 <;> push_cast <;> ring

#print axioms rounded_four_divisor_level_bounds
end PrimeShifts
