module
public import Goldbach.IntegerFactorSummable
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter PrimeShifts
open scoped Topology

/-- Integer-source factor, set to one away from the primes. -/
noncomputable def integerDensityFactor (m : ℕ) (h : Fin m → ℤ)
    (s : Fin m → ℂ) (p : ℕ) : ℂ :=
  if p.Prime then integerSourceFactor m h p s else 1

/-- The integer-source Euler product is absolutely multipliable on every
positive Fourier half-plane, including zero and repeated offsets. -/
theorem integerDensityFactor_multipliable {m : ℕ} (h : Fin m → ℤ)
    (s : Fin m → ℂ) (σ : ℝ) (hσ : 0 < σ) (hs : ∀ i, σ ≤ (s i).re) :
    Multipliable (integerDensityFactor m h s) := by
  classical
  have hm := multipliable_one_add_of_summable
    (integerSourceFactor_summable_sub_one h s σ hσ hs).norm
  convert hm using 1
  funext p
  by_cases hp : p.Prime <;> simp [integerDensityFactor, hp] <;> ring

#print axioms integerDensityFactor_multipliable
end GoldbachEvenClasses
