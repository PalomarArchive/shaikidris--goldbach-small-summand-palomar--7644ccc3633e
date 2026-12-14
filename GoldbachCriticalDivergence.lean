module
public import GoldbachCriticalDensity
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter
open scoped Topology Classical

/-- Vanishing Goldbach misses force the cutoff to exceed every fixed
multiple of log X log log X, provided the uniform obstruction holds. -/
theorem density_one_forces_cutoff_divergence_of_obstruction (θ : ℝ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hobs : ∀ A : ℝ, 0 < A → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ x : ℝ in atTop, ∀ y : ℝ,
      x^θ ≤ y → y ≤ x → ∀ P : Finset ℕ,
        (∀ p ∈ P, p ≤ ⌊(Real.log x)^2⌋₊ ∧ p % 2 = 1) → (P.card:ℝ) ≤ (2*A)*Real.log x →
        let E := (Finset.Ioc ⌊x⌋₊ ⌊x+y⌋₊).filter (fun n => n % 2 = 0)
        ε ≤ (((E.filter (fun n => ∀ p ∈ P, ∃ d : ℕ,
          d ∣ n-p ∧ 2 ≤ d ∧ d < n-p)).card:ℝ)/(E.card:ℝ)))
    (Y : ℝ → ℝ) (H : ℝ → ℕ)
    (hY : ∀ᶠ x : ℝ in atTop, x^θ ≤ Y x ∧ Y x ≤ x)
    (hzero : Tendsto (fun x : ℝ => criticalGoldbachMissFraction x (Y x) (H x)) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ => (H x:ℝ)/(Real.log x * Real.log (Real.log x))) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  by_contra hn
  let A : ℝ := max (b+1) 1
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hbA : b < A := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hsmall : ∃ᶠ x : ℝ in atTop,
      (H x:ℝ)/(Real.log x * Real.log (Real.log x)) < b := by
    exact (not_eventually.mp hn).mono (fun x hx => lt_of_not_ge hx)
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x * Real.log (Real.log x) := by
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with x hx
    have hxpos : 0 < x := lt_trans (Real.exp_pos _) hx
    have hlog : 1 < Real.log x := (Real.lt_log_iff_exp_lt hxpos).mpr hx
    exact mul_pos (by linarith) (Real.log_pos hlog)
  have hfreq : ∃ᶠ x : ℝ in atTop,
      (H x:ℝ) ≤ A*Real.log x*Real.log (Real.log x) := by
    apply (hsmall.and_eventually hpos).mono
    intro x hx
    have hh := (div_lt_iff₀ hx.2).mp hx.1
    have hba := mul_lt_mul_of_pos_right hbA hx.2
    nlinarith
  exact (bounded_cutoff_prevents_density_one_of_obstruction θ A hθ hθ1 hA
    (hobs A hA) Y H hY hfreq) hzero

#print axioms density_one_forces_cutoff_divergence_of_obstruction
end GoldbachEvenClasses
