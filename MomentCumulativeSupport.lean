module
public import MomentActualMarker
public import CorrelationSimplexSupport
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory

/-- A simplex-supported integrand has a cumulative integral supported on the
same nonnegative simplex. -/
theorem orthantCumulative_simplex_support {j : ℕ} (f : (Fin j → ℝ) → ℝ)
    (ρ : ℝ) (hSupport : ∀ u, (∀ i, 0 ≤ u i) → ρ ≤ ∑ i, u i → f u = 0)
    (t : Fin j → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : ρ ≤ ∑ i, t i) :
    orthantCumulative f t = 0 := by
  classical
  unfold orthantCumulative
  apply MeasureTheory.integral_eq_zero_of_ae
  filter_upwards [] with u
  by_cases hu : ∀ i, t i ≤ u i
  · have hnonneg : ∀ i, 0 ≤ u i := fun i => (ht i).trans (hu i)
    have hsum : (∑ i, t i) ≤ ∑ i, u i := Finset.sum_le_sum (fun i hi => hu i)
    simp [hu, hSupport u hnonneg (hs.trans hsum)]
  · simp [hu]

/-- The actual truncated cumulative simplex test vanishes whenever the
logarithmic divisor tuple exceeds the simplex support budget. -/
theorem truncatedCumulativeSimplexTest_simplex_support (M j : ℕ)
    (w χ : ℝ → ℝ) (L ρ : ℝ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (t : Fin j → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : ρ ≤ ∑ i, t i) :
    (if j ≤ M then
      orthantCumulative (fun u : Fin j → ℝ =>
        (-1:ℝ)^j * χ (∑ i, u i) * ∏ i, w (u i)) t else 0) = 0 := by
  classical
  by_cases hj : j ≤ M
  · simp only [hj, ↓reduceIte]
    apply orthantCumulative_simplex_support _ ρ _ t ht hs
    intro u hu hsum
    have hsum0 : 0 ≤ ∑ i, u i := Finset.sum_nonneg (fun i hi => hu i)
    rw [hcut _ (by rw [abs_of_nonneg hsum0]; exact hsum), mul_zero, zero_mul]
  · simp [hj]

/-- The simplex support gives the actual divisor-product cutoff needed to
replace the unrestricted test weight by its bounded tuple representation. -/
theorem truncatedCumulativeSimplexTest_product_cutoff (M j N : ℕ)
    (w χ : ℝ → ℝ) (L ρ : ℝ) (hL : 0 < L)
    (hN : Real.exp (ρ*L) ≤ N) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (d : Fin j → ℕ) (hd : N < ∏ i, d i) :
    truncatedCumulativeSimplexTest M w χ L j d = 0 := by
  classical
  let F : EuclideanSpace ℝ (Fin j) → ℂ := fun x =>
    ((if j ≤ M then orthantCumulative (fun u : Fin j → ℝ =>
      (-1:ℝ)^j * χ (∑ i, u i) * ∏ i, w (u i)) (WithLp.ofLp x) else 0) : ℝ)
  have hSimplex : ∀ x : Fin j → ℝ, (∀ i, 0 ≤ x i) → ρ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0 := by
    intro x hx hs
    simp only [F, WithLp.ofLp_toLp, Complex.ofReal_eq_zero]
    exact truncatedCumulativeSimplexTest_simplex_support M j w χ L ρ hcut x hx hs.le
  have hz := simplex_support_implies_product_cutoff F ρ L N hL hN hSimplex d hd
  simpa [F, truncatedCumulativeSimplexTest] using hz

#print axioms orthantCumulative_simplex_support
#print axioms truncatedCumulativeSimplexTest_product_cutoff
end PrimeShifts
