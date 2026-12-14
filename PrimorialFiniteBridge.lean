module
public import CorrelationSimplexSupport
public import PrimorialCutoffFinal
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- The primorial-restricted series is exactly the finite coprime tuple
sum under the manuscript's simplex support condition. -/
theorem simplex_primorial_density_eq_full_tsum {m : ℕ}
    (h : Fin m → ℤ) (L σ : ℝ) (N W : ℕ)
    (F : EuclideanSpace ℝ (Fin m) → ℂ) (f : (Fin m → ℕ) → ℝ)
    (hL : 0 < L) (hN : Real.exp (σ*L) ≤ N)
    (hmatch : ∀ d, (f d : ℂ) = F (WithLp.toLp 2 (fun i => Real.log (d i)/L)))
    (hSimplex : ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) → σ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0) :
    (divisorDensity ((boundedCorrelationTuples m N).filter
      (fun d => ∀ i, (d i).Coprime W)) h f : ℂ) =
      ∑' d : Fin m → ℕ, if ∀ i, (d i).Coprime W then
        ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (primeTupleDensity h d : ℂ)) *
          F (WithLp.toLp 2 (fun i => Real.log (d i)/L)) else 0 := by
  classical
  let T := (boundedCorrelationTuples m N).filter (fun d => ∀ i, (d i).Coprime W)
  have hout : ∀ d ∉ T, (if ∀ i, (d i).Coprime W then
      ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (primeTupleDensity h d : ℂ)) *
        F (WithLp.toLp 2 (fun i => Real.log (d i)/L)) else 0) = 0 := by
    intro d hd
    by_cases hc : ∀ i, (d i).Coprime W
    · rw [ite_eq_left hc]
      have hnot : d ∉ boundedCorrelationTuples m N := by
        intro hmem
        exact hd (Finset.mem_filter.mpr ⟨hmem,hc⟩)
      exact boundedCorrelationTuples_outside_zero h L F
        (simplex_support_implies_product_cutoff F σ L N hL hN hSimplex) d hnot
    · simp [hc]
  rw [tsum_eq_sum (s := T) hout]
  unfold divisorDensity divisorCoefficient
  push_cast
  apply Finset.sum_congr rfl
  intro d hd
  have hc : ∀ i, (d i).Coprime W := (Finset.mem_filter.mp hd).2
  rw [hmatch, ite_eq_left hc]
  ring

#print axioms simplex_primorial_density_eq_full_tsum
end PrimeShifts
