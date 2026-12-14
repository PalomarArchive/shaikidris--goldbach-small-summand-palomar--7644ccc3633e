module
public import Goldbach.GlobalObstruction
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter PrimeShifts
open scoped Topology

/-- The global obstruction applies at every sufficiently large integer
start, for lists bounded by the manuscript's floor(log start)^2 radius. -/
theorem natural_start_original_obstruction (σ σ₁ θ τ ρ C : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hgap : (ρ+ρ)+(ρ+ρ) < σ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ a : ℕ in atTop,
      let L := Real.log a
      let Y := roundedFullY θ L
      ∀ P : Finset ℕ, (∀ p ∈ P, p ≤ ⌊L^2⌋₊ ∧ p % 2 = 1) → (P.card:ℝ) ≤ C*L →
        ε*(Y:ℝ) ≤ (((Finset.Ioc a (a+Y)).filter
          (fun n => n % 2 = 0 ∧ ∀ p ∈ P, ¬ (n-p).Prime)).card:ℝ) := by
  classical
  obtain ⟨ε,hε,hobs⟩ := manuscript_global_original_obstruction
    σ σ₁ θ τ ρ C hσ hσσ hστ hτ hτθ hθ hρ hρ1 hC hgap
  refine ⟨ε,hε,?_⟩
  have hlog : Tendsto (fun a : ℕ => Real.log (a:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually hobs, hlog.eventually_ge_atTop (Real.exp 1),
    eventually_ge_atTop (1:ℕ)] with a ha hL ha1
  have hapos : (0:ℝ) < a := by exact_mod_cast (show 0<a by omega)
  have hceil : ⌈Real.exp (Real.log (a:ℝ))⌉₊ = a := by
    rw [Real.exp_log hapos, Nat.ceil_natCast]
  have hlogL : (1:ℝ) ≤ Real.log (Real.log (a:ℝ)) := by
    simpa using Real.log_le_log (Real.exp_pos 1) hL
  have hfloor : ⌊(Real.log (a:ℝ))^2⌋₊ ≤
      ⌊(Real.log (a:ℝ))^2 * Real.log (Real.log (a:ℝ))⌋₊ := by
    apply Nat.floor_mono
    nlinarith [sq_nonneg (Real.log (a:ℝ))]
  dsimp only at ha ⊢
  intro P hP hcard
  have hP' : ∀ p ∈ P, p ≤ ⌊(Real.log (a:ℝ))^2 * Real.log (Real.log (a:ℝ))⌋₊ ∧ p % 2 = 1 := by
    intro p hp
    exact ⟨le_trans (hP p hp).1 hfloor,(hP p hp).2⟩
  simpa only [hceil] using ha P hP' hcard

#print axioms natural_start_original_obstruction
end GoldbachEvenClasses
