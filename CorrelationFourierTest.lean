module
public import CorrelationFourierNormalized
@[expose] public section
namespace PrimeShifts
open MeasureTheory FourierTransform
open scoped SchwartzMap FourierTransform ContDiff

/-- The smooth compact test function has the exponentially damped Fourier
representation used in the divisor correlation. -/
theorem compact_test_damped_fourier {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F) :
    ∃ W : 𝓢((Fin m → ℝ), ℂ), ∀ x : Fin m → ℝ,
      F (WithLp.toLp 2 x) = ∫ y : Fin m → ℝ,
        Complex.exp ((-(∑ i, (x i : ℂ))) -
          ((inner ℝ (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin m))
            (WithLp.toLp 2 x) : ℝ) : ℂ) * Complex.I) * W y := by
  classical
  let G : EuclideanSpace ℝ (Fin m) → ℂ := fun z =>
    Complex.exp (∑ i, Complex.ofRealCLM (z i)) * F z
  have hgcompact : HasCompactSupport G := hcompact.mul_left
  have hgsmooth : ContDiff ℝ ∞ G := by
    dsimp [G]
    have hsum : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin m) =>
        ∑ i, Complex.ofRealCLM (z i)) := by
      apply ContDiff.sum
      intro i hi
      exact Complex.ofRealCLM.contDiff.comp (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => ℝ) i).contDiff
    exact (Complex.contDiff_exp.comp hsum).mul hsmooth
  let g : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := hgcompact.toSchwartzMap hgsmooth
  obtain ⟨W,hW⟩ := coordinate_fourier_negative_phase g
  refine ⟨W, ?_⟩
  intro x
  have hrepr := hW x
  change Complex.exp (∑ i, (x i : ℂ)) * F (WithLp.toLp 2 x) = _ at hrepr
  have hcancel : Complex.exp (-(∑ i, (x i : ℂ))) *
      (Complex.exp (∑ i, (x i : ℂ)) * F (WithLp.toLp 2 x)) = F (WithLp.toLp 2 x) := by
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rw [← hcancel, hrepr, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

#print axioms compact_test_damped_fourier
end PrimeShifts
