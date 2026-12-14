module
public import CorrelationDensityAsymptotic
public import DivisorCorrelation
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory
open scoped SchwartzMap ContDiff

/-- Exact finite-to-infinite density bridge. The only support condition is
that every tuple outside the chosen finite set contributes zero. -/
theorem divisorDensity_eq_full_tsum {m : ℕ} (T : Finset (Fin m → ℕ))
    (h : Fin m → ℤ) (L : ℝ) (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (f : (Fin m → ℕ) → ℝ)
    (hmatch : ∀ d, (f d : ℂ) = F (WithLp.toLp 2 (fun i => Real.log (d i)/L)))
    (hout : ∀ d ∉ T,
      ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (primeTupleDensity h d : ℂ)) *
        F (WithLp.toLp 2 (fun i => Real.log (d i)/L)) = 0) :
    (divisorDensity T h f : ℂ) = ∑' d : Fin m → ℕ,
      ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (primeTupleDensity h d : ℂ)) *
        F (WithLp.toLp 2 (fun i => Real.log (d i)/L)) := by
  classical
  rw [tsum_eq_sum (s := T) (fun d hd => hout d hd)]
  unfold divisorDensity divisorCoefficient
  push_cast
  apply Finset.sum_congr rfl
  intro d hd
  rw [hmatch]
  ring

/-- A complex Fourier estimate supplies the real density-evaluation input
required by the finite prime-progression transfer. -/
theorem divisorDensity_real_error_of_fourier {m : ℕ} (T : Finset (Fin m → ℕ))
    (h : Fin m → ℤ) (L η : ℝ) (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (f : (Fin m → ℕ) → ℝ) (main : ℂ)
    (hmatch : ∀ d, (f d : ℂ) = F (WithLp.toLp 2 (fun i => Real.log (d i)/L)))
    (hout : ∀ d ∉ T,
      ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (primeTupleDensity h d : ℂ)) *
        F (WithLp.toLp 2 (fun i => Real.log (d i)/L)) = 0)
    (hfourier : ‖(∑' d : Fin m → ℕ,
      ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (primeTupleDensity h d : ℂ)) *
        F (WithLp.toLp 2 (fun i => Real.log (d i)/L))) - main‖ ≤ η) :
    |divisorDensity T h f - main.re| ≤ η := by
  have heq := divisorDensity_eq_full_tsum T h L F f hmatch hout
  rw [← heq] at hfourier
  have hre := Complex.abs_re_le_norm ((divisorDensity T h f : ℂ) - main)
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  exact hre.trans hfourier

#print axioms divisorDensity_real_error_of_fourier

#print axioms divisorDensity_eq_full_tsum
end PrimeShifts
