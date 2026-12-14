module
public import Goldbach.IntegerFourierEuler
public import CorrelationFiniteSupport
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory PrimeShifts
open scoped Topology SchwartzMap ContDiff

theorem boundedIntegerCorrelationTuples_outside_zero {m N : ℕ}
    (h : Fin m → ℤ) (L : ℝ) (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hSupport : ∀ d : Fin m → ℕ, N < (∏ i, d i) →
      F (WithLp.toLp 2 (fun i => Real.log (d i)/L)) = 0) :
    ∀ d ∉ boundedCorrelationTuples m N,
      ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (integerTupleDensity h d : ℂ)) *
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

/-- A supported conditioned finite density sum equals the exact Fourier
integral of its integer-source Euler product. -/
theorem bounded_integer_density_fourier_euler {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F) :
    ∃ W : 𝓢((Fin m → ℝ), ℂ), ∀ (h : Fin m → ℤ) (L : ℝ) (K N : ℕ), 0 < L →
      (∀ d : Fin m → ℕ, N < (∏ i, d i) →
        F (WithLp.toLp 2 (fun i => Real.log (d i)/L)) = 0) →
      (∑ d ∈ (boundedCorrelationTuples m N).filter (fun d => ∀ i, (d i).Coprime (primorial K)),
        ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (integerTupleDensity h d : ℂ)) *
          F (WithLp.toLp 2 (fun i => Real.log (d i)/L))) =
      ∫ y : Fin m → ℝ, W y * (∏' p : ℕ, integerPrimorialDensityFactor m h
        (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) (primeCutoff K) p) := by
  classical
  obtain ⟨W,hW⟩ := compact_test_integer_primorial_fourier_euler F hcompact hsmooth
  refine ⟨W, ?_⟩
  intro h L K N hL hSupport
  rw [← hW h L K hL]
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
  apply Finset.sum_congr rfl
  intro d hd
  have hc := (Finset.mem_filter.mp hd).2
  simp [hc]

/-- The real finite density sum appearing in the conditioned counting
estimate is the real part of the exact Euler integral. -/
theorem bounded_integer_real_density_fourier_euler {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F) :
    ∃ W : 𝓢((Fin m → ℝ), ℂ), ∀ (h : Fin m → ℤ) (L : ℝ) (K N : ℕ)
      (g : (Fin m → ℕ) → ℝ), 0 < L →
      (∀ d, (g d : ℂ) = F (WithLp.toLp 2 (fun i => Real.log (d i)/L))) →
      (∀ d : Fin m → ℕ, N < (∏ i, d i) →
        F (WithLp.toLp 2 (fun i => Real.log (d i)/L)) = 0) →
      (∑ d ∈ (boundedCorrelationTuples m N).filter (fun d => ∀ i, (d i).Coprime (primorial K)),
        divisorCoefficient g d * (integerTupleDensity h d:ℝ)) =
      (∫ y : Fin m → ℝ, W y * (∏' p : ℕ, integerPrimorialDensityFactor m h
        (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) (primeCutoff K) p)).re := by
  classical
  obtain ⟨W,hW⟩ := bounded_integer_density_fourier_euler F hcompact hsmooth
  refine ⟨W, ?_⟩
  intro h L K N g hL hmatch hSupport
  have heq := hW h L K N hL hSupport
  have hcast : ((∑ d ∈ (boundedCorrelationTuples m N).filter
        (fun d => ∀ i, (d i).Coprime (primorial K)),
      divisorCoefficient g d * (integerTupleDensity h d:ℝ) : ℝ) : ℂ) =
      ∑ d ∈ (boundedCorrelationTuples m N).filter (fun d => ∀ i, (d i).Coprime (primorial K)),
        ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (integerTupleDensity h d : ℂ)) *
          F (WithLp.toLp 2 (fun i => Real.log (d i)/L)) := by
    push_cast
    apply Finset.sum_congr rfl
    intro d hd
    unfold divisorCoefficient
    push_cast
    rw [hmatch]
    ring
  have hre := congrArg Complex.re (hcast.trans heq)
  simpa using hre

#print axioms bounded_integer_real_density_fourier_euler
#print axioms bounded_integer_density_fourier_euler
end GoldbachEvenClasses
