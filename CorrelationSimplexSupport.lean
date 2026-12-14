module
public import CorrelationFiniteSupport
@[expose] public section
namespace PrimeShifts
open Finset

/-- Simplex support on the nonnegative orthant implies the divisor-product
cutoff used by the prime-progression replacement. -/
theorem simplex_support_implies_product_cutoff {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ) (σ L : ℝ) (N : ℕ)
    (hL : 0 < L) (hN : Real.exp (σ*L) ≤ N)
    (hSimplex : ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) → σ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0) :
    ∀ d : Fin m → ℕ, N < (∏ i, d i) →
      F (WithLp.toLp 2 (fun i => Real.log (d i)/L)) = 0 := by
  classical
  intro d hd
  have hprod : 0 < ∏ i, d i := by omega
  have hdpos (i : Fin m) : 0 < d i := by
    apply Nat.pos_of_ne_zero
    intro hi
    have hz : (∏ j, d j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    omega
  have hlog (i : Fin m) : 0 ≤ Real.log (d i) :=
    Real.log_nonneg (by exact_mod_cast (hdpos i))
  apply hSimplex
  · intro i
    exact div_nonneg (hlog i) hL.le
  · have hpR : (N:ℝ) < (∏ i, (d i : ℝ)) := by exact_mod_cast hd
    have hexp : Real.exp (σ*L) < ∏ i, (d i:ℝ) := hN.trans_lt hpR
    have hlogprod := Real.log_lt_log (Real.exp_pos _) hexp
    rw [Real.log_exp, Real.log_prod (fun i _ => ne_of_gt (by exact_mod_cast hdpos i : 0 < (d i:ℝ)))] at hlogprod
    rw [← Finset.sum_div]
    exact (lt_div_iff₀ hL).2 (by nlinarith)

/-- The manuscript simplex support discharges the finite/infinite density
bridge at every product cutoff N ≥ exp(σL). -/
theorem simplex_divisorDensity_eq_full_tsum {m : ℕ}
    (h : Fin m → ℤ) (L σ : ℝ) (N : ℕ)
    (F : EuclideanSpace ℝ (Fin m) → ℂ) (f : (Fin m → ℕ) → ℝ)
    (hL : 0 < L) (hN : Real.exp (σ*L) ≤ N)
    (hmatch : ∀ d, (f d : ℂ) = F (WithLp.toLp 2 (fun i => Real.log (d i)/L)))
    (hSimplex : ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) → σ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0) :
    (divisorDensity (boundedCorrelationTuples m N) h f : ℂ) = ∑' d : Fin m → ℕ,
      ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (primeTupleDensity h d : ℂ)) *
        F (WithLp.toLp 2 (fun i => Real.log (d i)/L)) :=
  bounded_divisorDensity_eq_full_tsum h L F f hmatch
    (simplex_support_implies_product_cutoff F σ L N hL hN hSimplex)

#print axioms simplex_divisorDensity_eq_full_tsum

#print axioms simplex_support_implies_product_cutoff
end PrimeShifts
