module
public import MomentDiagonalCoefficient
public import MomentA3Assembly
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The diagonal coefficient in the concrete second moment obeys the
uniform (A.3) reduced-class estimate, including zero singular factors. -/
theorem moment_diagonal_coefficient_average_uniform (j : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Finset ℤ) (D : ℤ) (K : ℕ) (L : ℝ),
      (∀ a ∈ J, a ≠ 0) → 1 ≤ D → (∀ a ∈ J, |a| ≤ D) → 3 ≤ K →
      Real.log (2*(D:ℝ)) ≤ A*K → 0 < L →
      let W := ∏ p ∈ primeCutoff K, p
      let d : ℝ := ∏ p ∈ primeCutoff K, (p:ℝ) / ((p:ℝ)-1)
      let b := d/L
      |(∑ S ∈ J.powerset.filter (fun S => S.card = j),
        (fixedDimensionWeight j L S S).re) - reducedClassCoefficient J W j b| ≤
        (C / Real.log K) * reducedClassCoefficient J W j b := by
  classical
  obtain ⟨C,hC,hest⟩ := singular_subset_average_uniform j A hA
  refine ⟨C,hC,?_⟩
  intro J D K L hnz hD hbound hK hscale hL
  let W := ∏ p ∈ primeCutoff K, p
  let d : ℝ := ∏ p ∈ primeCutoff K, (p:ℝ) / ((p:ℝ)-1)
  let b := d/L
  let F : Finset ℤ → ℂ := fun S => if hc : S.card = j then
    ((L:ℂ)^j)⁻¹ * (∏' p : ℕ, singularPrimeFactor j (S.orderEmbOfFin hc) p) else 0
  have hfilter : J.powerset.filter (fun S => S.card = j) = J.powersetCard j := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  have hsum : (∑ S ∈ J.powerset.filter (fun S => S.card = j),
      (fixedDimensionWeight j L S S).re) = (∑ S ∈ J.powersetCard j, F S).re := by
    rw [hfilter, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro S hS
    have hs := (Finset.mem_powersetCard.mp hS).2
    simp only [F, dite_eq_left hs, fixed_dimension_weight_diagonal j L S hs]
  have ht := hest J D K L hnz hD hbound hK hscale hL
  dsimp only at ht ⊢
  change ‖(∑ S ∈ J.powersetCard j, F S) - (reducedClassCoefficient J W j b : ℂ)‖ ≤ _ at ht
  change |(∑ S ∈ J.powerset.filter (fun S => S.card = j),
    (fixedDimensionWeight j L S S).re) - reducedClassCoefficient J W j b| ≤ _
  rw [hsum]
  have hreal := Complex.abs_re_le_norm ((∑ S ∈ J.powersetCard j, F S) -
    (reducedClassCoefficient J W j b : ℂ))
  simp only [Complex.sub_re, Complex.ofReal_re] at hreal
  exact hreal.trans ht

#print axioms moment_diagonal_coefficient_average_uniform
end PrimeShifts
