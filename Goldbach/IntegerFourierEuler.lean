module
public import Goldbach.IntegerPrimorialDensity
@[expose] public section
namespace GoldbachEvenClasses
open Finset MeasureTheory PrimeShifts
open scoped SchwartzMap ContDiff

/-- Exact Fourier representation by the conditioned integer-source Euler
product, prior to the uniform asymptotic evaluation. -/
theorem compact_test_integer_primorial_fourier_euler {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F) :
    ∃ W : 𝓢((Fin m → ℝ), ℂ), ∀ (h : Fin m → ℤ) (L : ℝ) (K : ℕ), 0 < L →
      (∑' d : Fin m → ℕ, if ∀ i, (d i).Coprime (primorial K) then
        ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (integerTupleDensity h d : ℂ)) *
          F (WithLp.toLp 2 (fun i => Real.log (d i) / L)) else 0) =
      ∫ y : Fin m → ℝ, W y * (∏' p : ℕ, integerPrimorialDensityFactor m h
        (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) (primeCutoff K) p) := by
  classical
  obtain ⟨W,hW⟩ := compact_test_integer_primorial_density_fourier F hcompact hsmooth
  refine ⟨W, ?_⟩
  intro h L K hL
  rw [hW h L K hL]
  apply integral_congr_ae
  filter_upwards with y
  let s : Fin m → ℂ := fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)
  have hσ : 0 < (1:ℝ)/L := one_div_pos.mpr hL
  have hs (i : Fin m) : (1:ℝ)/L ≤ (s i).re := by
    dsimp [s]
    rw [Complex.div_ofReal_re]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
    exact le_rfl
  have hS (p : ℕ) (hp : p ∈ primeCutoff K) : p.Prime := (Finset.mem_filter.mp hp).2
  have hid := integerPrimorialDivisorFourierTerm_tsum_eq_euler h s (primeCutoff K) hS (1/L) hσ hs
  change W y * (∑' d, if ∀ i, (d i).Coprime (primorial K) then integerDivisorFourierTerm h s d else 0) = _
  simp_rw [← integerPrimorialDivisorFourierTerm_eq_coprime]
  rw [hid]

#print axioms compact_test_integer_primorial_fourier_euler
end GoldbachEvenClasses
