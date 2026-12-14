module
public import Goldbach.PairedPointBound
public import MomentConditionedDimensions
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory Set PrimeShifts
open scoped ContDiff SchwartzMap Topology

noncomputable def integerOffBlock (M j k : ℕ) (w χ : ℝ → ℝ)
    (J : Finset ℤ) (σ θ L : ℝ) (b : ℕ) : ℝ := by
  classical
  exact ∑ p ∈ ((J.powerset.filter (fun S => S.card = j)).product
    (J.powerset.filter (fun T => T.card = k))).filter (fun p => p.1 ≠ p.2),
      integerFixedPairedCorrelation M j k w χ σ θ L b p.1 p.2

noncomputable def integerDiagBlock (M j : ℕ) (w χ : ℝ → ℝ)
    (J : Finset ℤ) (σ θ L : ℝ) (b : ℕ) : ℝ :=
  ∑ S ∈ J.powersetCard j, integerFixedPairedCorrelation M j j w χ σ θ L b S S

noncomputable def integerClassMain (M j : ℕ) (w χ : ℝ → ℝ)
    (J : Finset ℤ) (L : ℝ) : ℝ :=
  let W := primorial (smallRadiusCutoff L)
  let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
  (J.card.choose j:ℝ) * d^j *
    (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
      (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ)

/-- Each conditioned dimension block is its unequal-pair part plus the
diagonal part when the two dimensions match. -/
theorem integer_dimension_block_split (M j k : ℕ) (w χ : ℝ → ℝ)
    (J : Finset ℤ) (σ θ L : ℝ) (b : ℕ) :
    (∑ S ∈ J.powerset.filter (fun S => S.card = j),
      ∑ T ∈ J.powerset.filter (fun T => T.card = k),
        integerFixedPairedCorrelation M j k w χ σ θ L b S T) =
      integerOffBlock M j k w χ J σ θ L b +
        if j = k then integerDiagBlock M j w χ J σ θ L b else 0 := by
  classical
  by_cases he : j = k
  · subst k
    simp only [↓reduceIte]
    have hfilter : J.powerset.filter (fun S => S.card = j) = J.powersetCard j := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    have hh := subset_square_sum_split (J.powersetCard j)
      (integerFixedPairedCorrelation M j j w χ σ θ L b)
    simpa only [hfilter, integerOffBlock, integerDiagBlock] using hh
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
    dsimp [integerOffBlock]
    change (∑ S ∈ A, ∑ T ∈ B, integerFixedPairedCorrelation M j k w χ σ θ L b S T) =
      ∑ p ∈ (A.product B).filter (fun p => p.1 ≠ p.2),
        integerFixedPairedCorrelation M j k w χ σ θ L b p.1 p.2
    rw [hall, Finset.product_eq_sprod, Finset.sum_product]


#print axioms integer_dimension_block_split
end GoldbachEvenClasses
