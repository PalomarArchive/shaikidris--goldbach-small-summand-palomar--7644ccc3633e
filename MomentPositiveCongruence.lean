module
public import MomentSplitPair
@[expose] public section
namespace PrimeShifts
open MeasureTheory Set Filter
open scoped Topology

/-- Agreement on the positive orthant determines each coordinate derivative
at points in its interior. -/
theorem negativeCoordinateDerivative_congr_positive {m : ℕ}
    (F G : (Fin m → ℝ) → ℂ)
    (h : ∀ u, (∀ q, 0 < u q) → F u = G u)
    (v : Fin m → ℝ) (hv : ∀ q, 0 < v q) (i : Fin m) :
    negativeCoordinateDerivative F i v = negativeCoordinateDerivative G i v := by
  classical
  have ht : ∀ᶠ t : ℝ in 𝓝 0, -v i < t := eventually_gt_nhds (by linarith [hv i])
  have he : (fun t : ℝ => F (coordShift v i t)) =ᶠ[𝓝 0]
      (fun t : ℝ => G (coordShift v i t)) := by
    filter_upwards [ht] with t ht
    apply h
    intro q
    by_cases hq : q = i
    · subst q
      simp only [coordShift, ite_true]
      linarith
    · simp [coordShift, hq, hv q]
  change -deriv (fun t : ℝ => F (coordShift v i t)) 0 =
    -deriv (fun t : ℝ => G (coordShift v i t)) 0
  rw [he.deriv_eq]

/-- Pair operators agree when their evaluation path stays in the interior and
the two input functions agree there. -/
theorem physicalPairOperator_congr_positive {m : ℕ}
    (F G : (Fin m → ℝ) → ℂ)
    (h : ∀ u, (∀ q, 0 < u q) → F u = G u)
    (a b : Fin m) (v : Fin m → ℝ)
    (hp : ∀ x : ℝ, 0 < x → ∀ q,
      0 < coordShift (coordShift v a x) b x q) :
    physicalPairOperator F a b v = physicalPairOperator G a b v := by
  have hfirst : ∀ u, (∀ q, 0 < u q) →
      negativeCoordinateDerivative F a u = negativeCoordinateDerivative G a u := by
    intro u hu
    exact negativeCoordinateDerivative_congr_positive F G h u hu a
  unfold physicalPairOperator
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  apply negativeCoordinateDerivative_congr_positive _ _ hfirst
  simpa [coordShift] using hp x hx


#print axioms negativeCoordinateDerivative_congr_positive
#print axioms physicalPairOperator_congr_positive
end PrimeShifts
