module
public import CorrelationFourierTest
public import CorrelationKernelUniform
public import CorrelationFourierTerm
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory
open scoped SchwartzMap ContDiff

/-- The manuscript's product of complex divisor powers is the damped
Fourier phase at the logarithmic divisor coordinates. -/
theorem divisor_frequency_phase {m : ℕ} (d : Fin m → ℕ) (L : ℝ)
    (hd : ∀ i, 0 < d i) (hL : L ≠ 0) (y : Fin m → ℝ) :
    (∏ i, (d i : ℂ) ^ (-((1+Complex.I*(y i:ℂ))/(L:ℂ)))) =
      Complex.exp ((-(∑ i, ((Real.log (d i) / L : ℝ) : ℂ))) -
        ((inner ℝ (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin m))
          (WithLp.toLp 2 (fun i => Real.log (d i) / L)) : ℝ) : ℂ) * Complex.I) := by
  classical
  have hp (i : Fin m) : (d i : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (hd i))
  simp_rw [Complex.cpow_def_of_ne_zero (hp _), ← Complex.exp_sum]
  congr 1
  rw [EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, star_trivial, Pi.star_apply]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  field_simp [hL]
  ring

/-- Damped inversion evaluated at every positive divisor tuple. -/
theorem compact_test_divisor_fourier {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F) :
    ∃ W : 𝓢((Fin m → ℝ), ℂ), ∀ (d : Fin m → ℕ) (L : ℝ),
      (∀ i, 0 < d i) → L ≠ 0 →
      F (WithLp.toLp 2 (fun i => Real.log (d i) / L)) =
        ∫ y : Fin m → ℝ,
          (∏ i, (d i : ℂ) ^ (-((1+Complex.I*(y i:ℂ))/(L:ℂ)))) * W y := by
  obtain ⟨W,hW⟩ := compact_test_damped_fourier F hcompact hsmooth
  refine ⟨W, ?_⟩
  intro d L hd hL
  rw [hW]
  apply integral_congr_ae
  filter_upwards with y
  rw [divisor_frequency_phase d L hd hL y]

#print axioms compact_test_divisor_fourier

#print axioms divisor_frequency_phase
end PrimeShifts
