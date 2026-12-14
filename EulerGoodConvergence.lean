module
public import EulerPrimeTail
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
@[expose] public section

namespace PrimeShifts

/-- The good-prime factors, extended by one off the good primes. -/
noncomputable def goodPrimeFactor (m : ℕ) (h : Fin m → ℤ) (s : Fin m → ℂ) (p : ℕ) : ℂ :=
  if p.Prime ∧ ¬ (p : ℤ) ∣ paperDiscriminant h then
    paperSourceFactor m h p s / paperComparisonFactor m h p s
  else 1

/-- The good-prime Euler product converges absolutely in the standard
summability-of-deviations sense, even if finitely many source factors vanish. -/
theorem goodPrimeFactor_summable_deviation (m : ℕ) (h : Fin m → ℤ)
    (s : Fin m → ℂ) (hshift : ∀ i, h i ≠ 0) (hs : ∀ i, 0 ≤ (s i).re) :
    Summable (fun p : ℕ => ‖goodPrimeFactor m h s p - 1‖) := by
  classical
  obtain ⟨C, hC, hc⟩ := paper_discriminant_goodPrime_local_bound m
  have hbase : Summable (fun p : ℕ => 1 / (p : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hdom : Summable (fun p : ℕ => C / (p : ℝ)^2) := by
    convert hbase.mul_left C using 1
    funext p
    ring
  apply hdom.of_nonneg_of_le (fun _ => norm_nonneg _) 
  intro p
  by_cases hp : p.Prime ∧ ¬ (p : ℤ) ∣ paperDiscriminant h
  · have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
    simpa [goodPrimeFactor, hp, paperSourceFactor, paperComparisonFactor] using
      hc h p s hp2 hshift hp.2 hs
  · simp only [goodPrimeFactor, hp, ↓reduceIte, sub_self, norm_zero]
    exact div_nonneg hC (sq_nonneg _)

/-- The indexed product over good primes exists in the complex numbers. -/
theorem goodPrimeFactor_multipliable (m : ℕ) (h : Fin m → ℤ)
    (s : Fin m → ℂ) (hshift : ∀ i, h i ≠ 0) (hs : ∀ i, 0 ≤ (s i).re) :
    Multipliable (goodPrimeFactor m h s) := by
  have hm := multipliable_one_add_of_summable
    (goodPrimeFactor_summable_deviation m h s hshift hs)
  convert hm using 1
  funext p
  ring

#print axioms goodPrimeFactor_summable_deviation
#print axioms goodPrimeFactor_multipliable
end PrimeShifts
