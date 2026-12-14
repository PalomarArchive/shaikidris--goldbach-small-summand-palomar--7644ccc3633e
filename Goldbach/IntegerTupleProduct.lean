module
public import Goldbach.IntegerFiniteProduct
public import CorrelationChoiceWeights
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

theorem integerFiniteEulerProduct_eq_divisorTuples {m : ℕ} (h : Fin m → ℤ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (s : Fin m → ℂ) :
    (∏ p : {p // p ∈ P}, integerSourceFactor m h p.1 s) =
      ∑ d ∈ primeSupportedTuples (m := m) P,
        ((∏ i : Fin m, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ) *
          ((d i : ℂ)^(-s i))) * (integerTupleDensity h d : ℂ)) := by
  classical
  rw [integerFiniteEulerProduct_eq_densityChoices h P hP s]
  unfold primeSupportedTuples
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro choice _
    congr 1
    let ext := extendPrimeChoice P choice
    have hsort : (∏ p : {p // p ∈ P},
        ((-1 : ℂ)^(choice p).card * ((p.1:ℝ):ℂ)^(-(∑ i ∈ choice p, s i)))) =
        ∏ p ∈ P, ((-1 : ℂ)^(ext p).card * ((p:ℝ):ℂ)^(-(∑ i ∈ ext p, s i))) := by
      rw [← Finset.prod_coe_sort P (fun p : ℕ =>
        (-1 : ℂ)^(ext p).card * ((p:ℝ):ℂ)^(-(∑ i ∈ ext p, s i)))]
      apply Finset.prod_congr rfl
      intro p hp
      simp [ext, extendPrimeChoice, p.2]
    rw [hsort]
    exact primeChoiceTuple_weight P hP ext s
  · intro a ha b hb heq
    exact primeChoiceTuple_injective P hP heq


#print axioms integerFiniteEulerProduct_eq_divisorTuples
end GoldbachEvenClasses
