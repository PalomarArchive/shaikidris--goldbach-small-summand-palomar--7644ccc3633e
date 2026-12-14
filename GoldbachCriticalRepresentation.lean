module
public import GoldbachCriticalDivergence
public import GoldbachRepresentationBridge
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter
open scoped Topology Classical

/-- Density one using the repository's Goldbach representation count forces
critical-scale divergence, assuming the uniform obstruction proposition. -/
theorem repository_density_one_forces_cutoff_divergence_of_obstruction (θ : ℝ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hobs : ∀ A : ℝ, 0 < A → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ x : ℝ in atTop, ∀ y : ℝ,
      x^θ ≤ y → y ≤ x → ∀ P : Finset ℕ,
        (∀ p ∈ P, p ≤ ⌊(Real.log x)^2⌋₊ ∧ p % 2 = 1) → (P.card:ℝ) ≤ (2*A)*Real.log x →
        let E := (Finset.Ioc ⌊x⌋₊ ⌊x+y⌋₊).filter (fun n => n % 2 = 0)
        ε ≤ (((E.filter (fun n => ∀ p ∈ P, ∃ d : ℕ,
          d ∣ n-p ∧ 2 ≤ d ∧ d < n-p)).card:ℝ)/(E.card:ℝ)))
    (Y : ℝ → ℝ) (H : ℝ → ℕ)
    (hY : ∀ᶠ x : ℝ in atTop, x^θ ≤ Y x ∧ Y x ≤ x)
    (hzero : Tendsto (fun x : ℝ =>
      (Goldbach.exceptionalEvenCount x (Y x) (H x):ℝ)/(Goldbach.evenBlock x (Y x)).card)
      atTop (𝓝 0)) :
    Tendsto (fun x : ℝ => (H x:ℝ)/(Real.log x * Real.log (Real.log x))) atTop atTop := by
  apply density_one_forces_cutoff_divergence_of_obstruction θ hθ hθ1 hobs Y H hY
  apply hzero.congr'
  filter_upwards [eventually_ge_atTop (6:ℝ)] with x hx
  exact (critical_miss_fraction_eq_repository x (Y x) (H x) hx).symm

#print axioms repository_density_one_forces_cutoff_divergence_of_obstruction
end GoldbachEvenClasses
