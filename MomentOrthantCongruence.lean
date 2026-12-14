module
public import MomentSplitPair
@[expose] public section
namespace PrimeShifts
open MeasureTheory Set Filter
open scoped Topology

/-- Agreement on the nonnegative orthant determines a coordinate derivative
at a point strictly inside the chosen coordinate, including boundary points
in the other coordinates. -/
theorem negativeCoordinateDerivative_congr_nonnegative {m : ℕ}
    (F G : (Fin m → ℝ) → ℂ)
    (h : ∀ u, (∀ q, 0 ≤ u q) → F u = G u)
    (v : Fin m → ℝ) (hv : ∀ q, 0 ≤ v q) (i : Fin m) (hi : 0 < v i) :
    negativeCoordinateDerivative F i v = negativeCoordinateDerivative G i v := by
  classical
  have ht : ∀ᶠ t : ℝ in 𝓝 0, -v i < t := eventually_gt_nhds (by linarith)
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

/-- The second differentiation can preserve strict positivity of another,
distinct coordinate while all other coordinates remain on the boundary. -/
theorem negativeCoordinateDerivative_congr_face {m : ℕ}
    (F G : (Fin m → ℝ) → ℂ) (a b : Fin m) (hab : a ≠ b)
    (h : ∀ u, (∀ q, 0 ≤ u q) → 0 < u a → F u = G u)
    (v : Fin m → ℝ) (hv : ∀ q, 0 ≤ v q) (ha : 0 < v a) (hb : 0 < v b) :
    negativeCoordinateDerivative F b v = negativeCoordinateDerivative G b v := by
  classical
  have ht : ∀ᶠ t : ℝ in 𝓝 0, -v b < t := eventually_gt_nhds (by linarith)
  have he : (fun t : ℝ => F (coordShift v b t)) =ᶠ[𝓝 0]
      (fun t : ℝ => G (coordShift v b t)) := by
    filter_upwards [ht] with t ht
    apply h
    · intro q
      by_cases hq : q = b
      · subst q
        simp only [coordShift, ite_true]
        linarith
      · simp [coordShift, hq, hv q]
    · simpa [coordShift, hab] using ha
  change -deriv (fun t : ℝ => F (coordShift v b t)) 0 =
    -deriv (fun t : ℝ => G (coordShift v b t)) 0
  rw [he.deriv_eq]

/-- Pair operators depend only on the nonnegative orthant when the starting
point is nonnegative and the two operated coordinates are distinct. -/
theorem physicalPairOperator_congr_nonnegative {m : ℕ}
    (F G : (Fin m → ℝ) → ℂ)
    (h : ∀ u, (∀ q, 0 ≤ u q) → F u = G u)
    (a b : Fin m) (hab : a ≠ b) (v : Fin m → ℝ) (hv : ∀ q, 0 ≤ v q) :
    physicalPairOperator F a b v = physicalPairOperator G a b v := by
  have hfirst : ∀ u, (∀ q, 0 ≤ u q) → 0 < u a →
      negativeCoordinateDerivative F a u = negativeCoordinateDerivative G a u := by
    intro u hu ha
    exact negativeCoordinateDerivative_congr_nonnegative F G h u hu a ha
  unfold physicalPairOperator
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hxpos : 0 < x := hx
  have hnonneg : ∀ q, 0 ≤ coordShift (coordShift v a x) b x q := by
    intro q
    simp only [coordShift]
    split_ifs <;> linarith [hv q, hxpos]
  have hpa : 0 < coordShift (coordShift v a x) b x a := by
    simp only [coordShift, ite_true, hab, ite_false, add_zero]
    linarith [hv a, hxpos]
  have hpb : 0 < coordShift (coordShift v a x) b x b := by
    simp only [coordShift, ite_true, Ne.symm hab, ite_false, add_zero]
    linarith [hv b, hxpos]
  change negativeCoordinateDerivative (negativeCoordinateDerivative F a) b
    (coordShift (coordShift v a x) b x) =
    negativeCoordinateDerivative (negativeCoordinateDerivative G a) b
    (coordShift (coordShift v a x) b x)
  exact negativeCoordinateDerivative_congr_face _ _ a b hab hfirst _ hnonneg hpa hpb

/-- A whole list of distinct-coordinate pair operators depends only on the
values of the input test on the nonnegative orthant. -/
theorem physicalPairOperators_congr_nonnegative {m : ℕ}
    (F G : (Fin m → ℝ) → ℂ)
    (h : ∀ u, (∀ q, 0 ≤ u q) → F u = G u)
    (ps : List (Fin m × Fin m)) (hps : ∀ p ∈ ps, p.1 ≠ p.2)
    (v : Fin m → ℝ) (hv : ∀ q, 0 ≤ v q) :
    physicalPairOperators F ps v = physicalPairOperators G ps v := by
  induction ps generalizing F G with
  | nil => exact h v hv
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    have hab : a ≠ b := hps (a,b) (by simp)
    have htail : ∀ p ∈ ps, p.1 ≠ p.2 := by
      intro p hp
      exact hps p (by simp [hp])
    have hnext : ∀ u, (∀ q, 0 ≤ u q) →
        physicalPairOperator F a b u = physicalPairOperator G a b u := by
      intro u hu
      exact physicalPairOperator_congr_nonnegative F G h a b hab u hu
    exact ih _ _ hnext htail

#print axioms physicalPairOperators_congr_nonnegative
#print axioms physicalPairOperator_congr_nonnegative
end PrimeShifts
