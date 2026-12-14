module
public import GoldbachCriticalAllPrimes
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter
open scoped Topology Classical

/-- Fraction of even endpoints not represented using a prime at most h. -/
noncomputable def criticalGoldbachMissFraction (x y : ℝ) (h : ℕ) : ℝ :=
  let E := (Finset.Ioc ⌊x⌋₊ ⌊x+y⌋₊).filter (fun n => n % 2 = 0)
  (((E.filter (fun n => ∀ p ∈ Nat.primesLE h, ¬ (n-p).Prime)).card:ℝ)/(E.card:ℝ))

/-- A cutoff below a fixed critical multiple on an unbounded set of starts
cannot have vanishing miss fraction on admissible blocks. -/
theorem bounded_cutoff_prevents_density_one_of_obstruction (θ A : ℝ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hA : 0 < A)
    (hobs : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ x : ℝ in atTop, ∀ y : ℝ,
      x^θ ≤ y → y ≤ x → ∀ P : Finset ℕ,
        (∀ p ∈ P, p ≤ ⌊(Real.log x)^2⌋₊ ∧ p % 2 = 1) → (P.card:ℝ) ≤ (2*A)*Real.log x →
        let E := (Finset.Ioc ⌊x⌋₊ ⌊x+y⌋₊).filter (fun n => n % 2 = 0)
        ε ≤ (((E.filter (fun n => ∀ p ∈ P, ∃ d : ℕ,
          d ∣ n-p ∧ 2 ≤ d ∧ d < n-p)).card:ℝ)/(E.card:ℝ)))
    (Y : ℝ → ℝ) (H : ℝ → ℕ)
    (hY : ∀ᶠ x : ℝ in atTop, x^θ ≤ Y x ∧ Y x ≤ x)
    (hfrequent : ∃ᶠ x : ℝ in atTop,
      (H x:ℝ) ≤ A*Real.log x*Real.log (Real.log x)) :
    ¬ Tendsto (fun x : ℝ => criticalGoldbachMissFraction x (Y x) (H x)) atTop (𝓝 0) := by
  obtain ⟨ε,hε,hmiss⟩ := critical_cutoff_all_prime_miss_of_obstruction θ A hθ hθ1 hA hobs
  intro hzero
  have hsmall : ∀ᶠ x : ℝ in atTop, criticalGoldbachMissFraction x (Y x) (H x) < ε :=
    hzero.eventually (Iio_mem_nhds hε)
  have hboth := hfrequent.and_eventually (hY.and (hmiss.and hsmall))
  obtain ⟨x,hbound,hYx,hmx,hsx⟩ := hboth.exists
  have hlow := hmx (Y x) hYx.1 hYx.2 (H x) hbound
  change ε ≤ criticalGoldbachMissFraction x (Y x) (H x) at hlow
  linarith

#print axioms bounded_cutoff_prevents_density_one_of_obstruction
end GoldbachEvenClasses
