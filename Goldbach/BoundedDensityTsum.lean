module
public import Goldbach.BoundedIntegerFourier
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- The finite real density sum equals the real part of the full restricted
integer density series whenever the test has the stated product support. -/
theorem bounded_integer_real_density_eq_tsum {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ) (h : Fin m → ℤ)
    (L : ℝ) (K N : ℕ) (g : (Fin m → ℕ) → ℝ)
    (hmatch : ∀ d, (g d : ℂ) = F (WithLp.toLp 2 (fun i => Real.log (d i)/L)))
    (hSupport : ∀ d : Fin m → ℕ, N < (∏ i, d i) →
        F (WithLp.toLp 2 (fun i => Real.log (d i)/L)) = 0) :
    (∑ d ∈ (boundedCorrelationTuples m N).filter
      (fun d => ∀ i, (d i).Coprime (primorial K)),
      divisorCoefficient g d * (integerTupleDensity h d:ℝ)) =
      (∑' d : Fin m → ℕ, if ∀ i, (d i).Coprime (primorial K) then
        ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (integerTupleDensity h d : ℂ)) *
          F (WithLp.toLp 2 (fun i => Real.log (d i)/L)) else 0).re := by
  classical
  let T := (boundedCorrelationTuples m N).filter (fun d => ∀ i, (d i).Coprime (primorial K))
  have hout (d : Fin m → ℕ) (hd : d ∉ T) :
      (if ∀ i, (d i).Coprime (primorial K) then
        ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (integerTupleDensity h d : ℂ)) *
          F (WithLp.toLp 2 (fun i => Real.log (d i)/L)) else 0) = 0 := by
    split_ifs with hc
    · have hnot : d ∉ boundedCorrelationTuples m N := by
        intro hm
        exact hd (Finset.mem_filter.mpr ⟨hm,hc⟩)
      exact boundedIntegerCorrelationTuples_outside_zero h L F hSupport d hnot
    · rfl
  rw [tsum_eq_sum (s := T) hout]
  have hcast : ((∑ d ∈ T, divisorCoefficient g d * (integerTupleDensity h d:ℝ) : ℝ) : ℂ) =
      ∑ d ∈ T, if ∀ i, (d i).Coprime (primorial K) then
        ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (integerTupleDensity h d : ℂ)) *
          F (WithLp.toLp 2 (fun i => Real.log (d i)/L)) else 0 := by
    push_cast
    apply Finset.sum_congr rfl
    intro d hd
    have hc := (Finset.mem_filter.mp hd).2
    unfold divisorCoefficient
    push_cast
    rw [hmatch]
    all_goals simp_all only [ite_true, div_eq_mul_inv, mul_comm]
    all_goals try rw [if_pos hc]
    all_goals ring
  have hre := congrArg Complex.re hcast
  simpa [T] using hre

#print axioms bounded_integer_real_density_eq_tsum
end GoldbachEvenClasses
