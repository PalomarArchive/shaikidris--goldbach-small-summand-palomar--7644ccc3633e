module
public import CorrelationFourierDivisor
public import CorrelationFourierExchange
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory
open scoped SchwartzMap ContDiff

/-- The actual Möbius-weighted divisor-density series is represented by
its Schwartz-weighted Fourier integral, without extra summability inputs. -/
theorem compact_test_density_fourier {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F) :
    ∃ W : 𝓢((Fin m → ℝ), ℂ), ∀ (h : Fin m → ℤ) (L : ℝ), 0 < L →
      (∑' d : Fin m → ℕ,
        ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (primeTupleDensity h d : ℂ)) *
          F (WithLp.toLp 2 (fun i => Real.log (d i) / L))) =
      ∫ y : Fin m → ℝ, W y * (∑' d : Fin m → ℕ, divisorFourierTerm h
        (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) d) := by
  classical
  obtain ⟨W,hW⟩ := compact_test_divisor_fourier F hcompact hsmooth
  refine ⟨W, ?_⟩
  intro h L hL
  rw [← divisorFourierSeries_integral_exchange volume W h L hL]
  apply tsum_congr
  intro d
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

#print axioms compact_test_density_fourier
end PrimeShifts
