module
public import CorrelationFourierDivisor
public import CorrelationPrimorialExchange
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory
open scoped SchwartzMap ContDiff

/-- Fourier representation for the divisor-density series restricted to
coordinates coprime to the primorial. -/
theorem compact_test_primorial_density_fourier {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F) :
    ∃ W : 𝓢((Fin m → ℝ), ℂ), ∀ (h : Fin m → ℤ) (L : ℝ) (K : ℕ), 0 < L →
      (∑' d : Fin m → ℕ, if ∀ i, (d i).Coprime (primorial K) then
        ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (primeTupleDensity h d : ℂ)) *
          F (WithLp.toLp 2 (fun i => Real.log (d i) / L)) else 0) =
      ∫ y : Fin m → ℝ, W y * (∑' d : Fin m → ℕ,
        if ∀ i, (d i).Coprime (primorial K) then divisorFourierTerm h
          (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) d else 0) := by
  classical
  obtain ⟨W,hW⟩ := compact_test_divisor_fourier F hcompact hsmooth
  refine ⟨W, ?_⟩
  intro h L K hL
  simp_rw [← primorialDivisorFourierTerm_eq_coprime]
  rw [← primorialDivisorSeries_integral_exchange volume W h (primeCutoff K) L hL]
  apply tsum_congr
  intro d
  by_cases hc : ∀ i, (d i).Coprime (primorial K)
  · simp only [primorialDivisorFourierTerm_eq_coprime]
    simp_rw [if_pos hc]
    by_cases hd : ∀ i, 0 < d i
    · rw [hW d L hd (ne_of_gt hL), ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      unfold divisorFourierTerm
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
      have hterm (y : Fin m → ℝ) : divisorFourierTerm h
          (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) d = 0 := by
        unfold divisorFourierTerm
        rw [Finset.prod_mul_distrib, hm]
        simp
      simp [hterm]
  · simp only [hc, if_false, primorialDivisorFourierTerm_eq_coprime, mul_zero, integral_zero]

#print axioms compact_test_primorial_density_fourier
end PrimeShifts
