module
public import CorrelationFiniteDensityBridge
@[expose] public section
namespace PrimeShifts
open Finset

/-- Finite collection containing exactly the squarefree divisor tuples
within the product cutoff. -/
noncomputable def boundedCorrelationTuples (m N : ℕ) : Finset (Fin m → ℕ) := by
  classical
  exact supportedDivisorTuples (Fintype.piFinset (fun _ : Fin m => Finset.range (N+1))) N

/-- Every nonzero term in the full Fourier density sum lies in the finite
squarefree product-cutoff collection. -/
theorem boundedCorrelationTuples_outside_zero {m N : ℕ}
    (h : Fin m → ℤ) (L : ℝ) (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hSupport : ∀ d : Fin m → ℕ, N < (∏ i, d i) →
      F (WithLp.toLp 2 (fun i => Real.log (d i)/L)) = 0) :
    ∀ d ∉ boundedCorrelationTuples m N,
      ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (primeTupleDensity h d : ℂ)) *
        F (WithLp.toLp 2 (fun i => Real.log (d i)/L)) = 0 := by
  classical
  intro d hd
  by_cases hsf : ∀ i, Squarefree (d i)
  · by_cases hp : (∏ i, d i) ≤ N
    · have hdmem : d ∈ boundedCorrelationTuples m N := by
        unfold boundedCorrelationTuples supportedDivisorTuples
        apply Finset.mem_filter.mpr
        refine ⟨?_,hsf,hp⟩
        apply Fintype.mem_piFinset.mpr
        intro i
        apply Finset.mem_range.mpr
        have hprod : d i ≤ ∏ i, d i := by
          apply Finset.single_le_prod (s := Finset.univ)
          · intro j hj
            exact Nat.one_le_iff_ne_zero.mpr (hsf j).ne_zero
          · exact Finset.mem_univ i
        omega
      exact (hd hdmem).elim
    · rw [hSupport d (lt_of_not_ge hp), mul_zero]
  · obtain ⟨i,hi⟩ := not_forall.mp hsf
    have hzero : (∏ j, ((ArithmeticFunction.moebius (d j) : ℤ) : ℂ)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hi]
    rw [hzero, zero_mul, zero_mul]

/-- The full analytic density series equals the finite density sum at the
natural product cutoff, assuming the test function vanishes past that cutoff. -/
theorem bounded_divisorDensity_eq_full_tsum {m N : ℕ}
    (h : Fin m → ℤ) (L : ℝ) (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (f : (Fin m → ℕ) → ℝ)
    (hmatch : ∀ d, (f d : ℂ) = F (WithLp.toLp 2 (fun i => Real.log (d i)/L)))
    (hSupport : ∀ d : Fin m → ℕ, N < (∏ i, d i) →
      F (WithLp.toLp 2 (fun i => Real.log (d i)/L)) = 0) :
    (divisorDensity (boundedCorrelationTuples m N) h f : ℂ) = ∑' d : Fin m → ℕ,
      ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (primeTupleDensity h d : ℂ)) *
        F (WithLp.toLp 2 (fun i => Real.log (d i)/L)) :=
  divisorDensity_eq_full_tsum _ h L F f hmatch (boundedCorrelationTuples_outside_zero h L F hSupport)

#print axioms bounded_divisorDensity_eq_full_tsum

#print axioms boundedCorrelationTuples_outside_zero
end PrimeShifts
