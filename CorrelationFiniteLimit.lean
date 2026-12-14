module
public import CorrelationFinitePrimeChoices
public import EulerDensityProduct
@[expose] public section

namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- The finite sum over coordinate-subset choices for primes below K. -/
noncomputable def finiteDensityChoiceSum {m : ℕ} (h : Fin m → ℤ)
    (s : Fin m → ℂ) (K : ℕ) : ℂ := by
  classical
  let P := (Finset.range K).filter Nat.Prime
  exact ∑ choice : ({p // p ∈ P} → Finset (Fin m)),
        ((∏ p : {p // p ∈ P},
            ((-1 : ℂ)^(choice p).card * ((p.1 : ℝ) : ℂ)^(-(∑ i ∈ choice p, s i)))) *
          (primeTupleDensity h (primeChoiceTuple P (extendPrimeChoice P choice)) : ℂ))

/-- Finite prime-choice sums converge to the complete density Euler product.
This does not yet identify the choice-indexed sum with a sum over divisor tuples. -/
theorem finiteDensityChoiceSum_tendsto {m : ℕ} (h : Fin m → ℤ)
    (s : Fin m → ℂ) (hshift : ∀ i, h i ≠ 0) (hs : ∀ i, 0 < (s i).re) :
    Tendsto (finiteDensityChoiceSum h s) atTop
      (𝓝 (∏' p : ℕ, paperDensityFactor m h s p)) := by
  classical
  have hhas := paperDensityFactor_hasProd m h s hshift hs
  rw [hhas.tprod_eq]
  have hprod := hhas.tendsto_prod_nat
  apply hprod.congr'
  filter_upwards with K
  let P := (Finset.range K).filter Nat.Prime
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := (Finset.mem_filter.mp hp).2
  have hfinite := finitePrimeEulerProduct_eq_densityChoices h P hP s
  have hfinite' : (∏ p : {p // p ∈ P}, paperSourceFactor m h p.1 s) =
      finiteDensityChoiceSum h s K := hfinite
  rw [← hfinite']
  have hsort : (∏ p : {p // p ∈ P}, paperSourceFactor m h p.1 s) =
      ∏ p ∈ P, paperSourceFactor m h p s := Finset.prod_coe_sort P (fun p : ℕ => paperSourceFactor m h p s)
  rw [hsort]
  dsimp only [P]
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p hp
  by_cases hprime : p.Prime <;> simp [paperDensityFactor, hprime]

#print axioms finiteDensityChoiceSum_tendsto
end PrimeShifts
