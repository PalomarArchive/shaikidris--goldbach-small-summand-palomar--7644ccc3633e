module
public import Goldbach.PaperObstruction
public import GoldbachCriticalRepresentation
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter
open scoped Topology Classical

/-- Density one for the repository's Goldbach representation count forces
critical-cutoff divergence on every admissible family of real blocks. -/
theorem repository_density_one_forces_cutoff_divergence (θ : ℝ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (Y : ℝ → ℝ) (H : ℝ → ℕ)
    (hY : ∀ᶠ x : ℝ in atTop, x^θ ≤ Y x ∧ Y x ≤ x)
    (hzero : Tendsto (fun x : ℝ =>
      (Goldbach.exceptionalEvenCount x (Y x) (H x):ℝ)/(Goldbach.evenBlock x (Y x)).card)
      atTop (𝓝 0)) :
    Tendsto (fun x : ℝ => (H x:ℝ)/(Real.log x * Real.log (Real.log x))) atTop atTop := by
  apply repository_density_one_forces_cutoff_divergence_of_obstruction θ hθ hθ1 ?_ Y H hY hzero
  intro A hA
  exact manuscript_real_composite_obstruction θ (2*A) hθ hθ1 (by positivity)

/-- Every fixed critical cutoff leaves a uniformly positive fraction of
unrepresented even endpoints in every sufficiently large admissible block. -/
theorem repository_critical_cutoff_positive_miss (θ A : ℝ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hA : 0 < A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ x : ℝ in atTop, ∀ y : ℝ,
      x^θ ≤ y → y ≤ x → ∀ h : ℕ,
      (h:ℝ) ≤ A*Real.log x*Real.log (Real.log x) →
      ε ≤ (Goldbach.exceptionalEvenCount x y h:ℝ)/(Goldbach.evenBlock x y).card := by
  obtain ⟨ε,hε,hmiss⟩ := critical_cutoff_all_prime_miss_of_obstruction θ A hθ hθ1 hA
    (manuscript_real_composite_obstruction θ (2*A) hθ hθ1 (by positivity))
  refine ⟨ε,hε,?_⟩
  filter_upwards [hmiss,eventually_ge_atTop (6:ℝ)] with x hx hx6
  intro y hy hyx h hh
  have hm := hx y hy hyx h hh
  change ε ≤ criticalGoldbachMissFraction x y h at hm
  rwa [critical_miss_fraction_eq_repository x y h hx6] at hm

#print axioms repository_critical_cutoff_positive_miss
#print axioms repository_density_one_forces_cutoff_divergence
end GoldbachEvenClasses
