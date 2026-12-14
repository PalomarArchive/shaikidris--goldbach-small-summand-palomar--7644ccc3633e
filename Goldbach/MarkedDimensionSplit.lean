module
public import Goldbach.MarkedPointBound
public import MomentConditionedDimensions
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory Set PrimeShifts
open scoped ContDiff SchwartzMap Topology

noncomputable def integerMarkedOffBlock (M j k : ℕ) (w χ G : ℝ → ℝ)
    (J : Finset ℤ) (σ θ L : ℝ) (b : ℕ) (a : ℤ) : ℝ := by
  classical
  exact ∑ p ∈ ((J.powerset.filter (fun S => S.card = j)).product
    (J.powerset.filter (fun T => T.card = k))).filter (fun p => p.1 ≠ p.2),
      integerFixedMarkedCorrelation M j k w χ G σ θ L b a p.1 p.2

noncomputable def integerMarkedDiagBlock (M j : ℕ) (w χ G : ℝ → ℝ)
    (J : Finset ℤ) (σ θ L : ℝ) (b : ℕ) (a : ℤ) : ℝ :=
  ∑ S ∈ J.powersetCard j, integerFixedMarkedCorrelation M j j w χ G σ θ L b a S S

/-- Each conditioned dimension block is its unequal-pair part plus the
diagonal part when the two dimensions match. -/
theorem integer_marked_dimension_block_split (M j k : ℕ) (w χ G : ℝ → ℝ)
    (J : Finset ℤ) (σ θ L : ℝ) (b : ℕ) (a : ℤ) :
    (∑ S ∈ J.powerset.filter (fun S => S.card = j),
      ∑ T ∈ J.powerset.filter (fun T => T.card = k),
        integerFixedMarkedCorrelation M j k w χ G σ θ L b a S T) =
      integerMarkedOffBlock M j k w χ G J σ θ L b a +
        if j = k then integerMarkedDiagBlock M j w χ G J σ θ L b a else 0 := by
  classical
  by_cases he : j = k
  · subst k
    simp only [↓reduceIte]
    have hfilter : J.powerset.filter (fun S => S.card = j) = J.powersetCard j := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    have hh := subset_square_sum_split (J.powersetCard j)
      (integerFixedMarkedCorrelation M j j w χ G σ θ L b a)
    simpa only [hfilter, integerMarkedOffBlock, integerMarkedDiagBlock] using hh
  · simp only [he, ite_false, add_zero]
    let A := J.powerset.filter (fun S => S.card = j)
    let B := J.powerset.filter (fun T => T.card = k)
    have hall : (A.product B).filter (fun p => p.1 ≠ p.2) = A.product B := by
      apply Finset.filter_eq_self.mpr
      intro p hp
      have ⟨hs,ht⟩ := Finset.mem_product.mp hp
      have hs' := (Finset.mem_filter.mp hs).2
      have ht' := (Finset.mem_filter.mp ht).2
      intro hp'
      exact he (hs'.symm.trans (hp' ▸ ht'))
    dsimp [integerMarkedOffBlock]
    change (∑ S ∈ A, ∑ T ∈ B, integerFixedMarkedCorrelation M j k w χ G σ θ L b a S T) =
      ∑ p ∈ (A.product B).filter (fun p => p.1 ≠ p.2),
        integerFixedMarkedCorrelation M j k w χ G σ θ L b a p.1 p.2
    rw [hall, Finset.product_eq_sprod, Finset.sum_product]


#print axioms integer_marked_dimension_block_split
end GoldbachEvenClasses
