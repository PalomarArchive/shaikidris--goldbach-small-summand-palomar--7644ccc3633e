module
public import CorrelationFourierDivisor
public import Goldbach.IntegerPrimorialExchange
@[expose] public section
namespace GoldbachEvenClasses
open Finset MeasureTheory PrimeShifts
open scoped SchwartzMap ContDiff

theorem integerPrimorialDivisorFourierTerm_eq_coprime {m : ℕ} (h : Fin m → ℤ)
    (s : Fin m → ℂ) (K : ℕ) (d : Fin m → ℕ) :
    integerPrimorialDivisorFourierTerm h s (primeCutoff K) d =
      if ∀ i, (d i).Coprime (primorial K) then integerDivisorFourierTerm h s d else 0 := by
  classical
  unfold integerPrimorialDivisorFourierTerm
  simp only [coprime_primorial_iff]

/-- Fourier representation for the divisor-density series restricted to
coordinates coprime to the primorial. -/
theorem compact_test_integer_primorial_density_fourier {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F) :
    ∃ W : 𝓢((Fin m → ℝ), ℂ), ∀ (h : Fin m → ℤ) (L : ℝ) (K : ℕ), 0 < L →
      (∑' d : Fin m → ℕ, if ∀ i, (d i).Coprime (primorial K) then
        ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (integerTupleDensity h d : ℂ)) *
          F (WithLp.toLp 2 (fun i => Real.log (d i) / L)) else 0) =
      ∫ y : Fin m → ℝ, W y * (∑' d : Fin m → ℕ,
        if ∀ i, (d i).Coprime (primorial K) then integerDivisorFourierTerm h
          (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) d else 0) := by
  classical
  obtain ⟨W,hW⟩ := compact_test_divisor_fourier F hcompact hsmooth
  refine ⟨W, ?_⟩
  intro h L K hL
  simp_rw [← integerPrimorialDivisorFourierTerm_eq_coprime]
  rw [← integerPrimorialDivisorSeries_integral_exchange volume W h (primeCutoff K) L hL]
  apply tsum_congr
  intro d
  by_cases hc : ∀ i, (d i).Coprime (primorial K)
  · simp only [integerPrimorialDivisorFourierTerm_eq_coprime]
    simp_rw [if_pos hc]
    by_cases hd : ∀ i, 0 < d i
    · rw [hW d L hd (ne_of_gt hL), ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      unfold integerDivisorFourierTerm
      rw [Finset.prod_mul_distrib]
      ring
    · have hz : ∃ i, d i = 0 := by
        push_neg at hd
        obtain ⟨i,hi⟩ := hd
        exact ⟨i, by omega⟩
      obtain ⟨i,hi⟩ := hz
      have hm : (∏ j, ((ArithmeticFunction.moebius (d j) : ℤ) : ℂ)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [hi]
      rw [hm, zero_mul, zero_mul]
      have hterm (y : Fin m → ℝ) : integerDivisorFourierTerm h
          (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) d = 0 := by
        unfold integerDivisorFourierTerm
        rw [Finset.prod_mul_distrib, hm]
        simp
      simp [hterm]
  · simp only [hc, if_false, integerPrimorialDivisorFourierTerm_eq_coprime, mul_zero, integral_zero]

#print axioms compact_test_integer_primorial_density_fourier
end GoldbachEvenClasses
