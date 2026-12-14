module
public import MomentFourierBridge
public import CorrelationFourierTest
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
@[expose] public section
namespace PrimeShifts
open MeasureTheory
open scoped SchwartzMap ContDiff

/-- Exponential damping cancels the value term in the singleton kernel. -/
theorem compactTest_singleton_factor {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F) :
    ∃ W : 𝓢((Fin m → ℝ), ℂ), ∀ (v : Fin m → ℝ) (i : Fin m),
      (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ))) =
      -(Complex.exp (∑ q, (v q : ℂ)) *
        deriv (fun t : ℝ => F (WithLp.toLp 2 (fun q => v q + if q = i then t else 0))) 0) := by
  classical
  let G : EuclideanSpace ℝ (Fin m) → ℂ := fun z =>
    Complex.exp (∑ q, Complex.ofRealCLM (z q)) * F z
  have hGc : HasCompactSupport G := hcompact.mul_left
  have hGs : ContDiff ℝ ∞ G := by
    dsimp [G]
    have hsum : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin m) => ∑ q, Complex.ofRealCLM (z q)) := by
      apply ContDiff.sum
      intro q hq
      exact Complex.ofRealCLM.contDiff.comp (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => ℝ) q).contDiff
    exact (Complex.contDiff_exp.comp hsum).mul hsmooth
  let g : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := hGc.toSchwartzMap hGs
  obtain ⟨W,hW⟩ := singleton_factor_test_derivative g
  refine ⟨W, ?_⟩
  intro v i
  have hpath : ContDiff ℝ ∞ (fun t : ℝ => WithLp.toLp 2 (fun q => v q + if q = i then t else 0)) := by
    apply PiLp.contDiff_toLp.comp
    apply contDiff_pi.mpr
    intro q
    by_cases hqi : q = i <;> simp [hqi] <;> fun_prop
  have hf : DifferentiableAt ℝ
      (fun t : ℝ => F (WithLp.toLp 2 (fun q => v q + if q = i then t else 0))) 0 :=
    ((hsmooth.comp hpath).differentiable (by simp)).differentiableAt
  have hline (t : ℝ) :
      g (WithLp.toLp 2 (fun q => v q + if q = i then t else 0)) =
      Complex.exp ((∑ q, (v q : ℂ)) + (t : ℂ)) *
        F (WithLp.toLp 2 (fun q => v q + if q = i then t else 0)) := by
    change Complex.exp (∑ q, ((v q + if q = i then t else 0 : ℝ) : ℂ)) * _ = _
    congr 2
    simp only [Complex.ofReal_add, Finset.sum_add_distrib]
    have hi : (∑ q : Fin m, ((if q = i then t else 0 : ℝ) : ℂ)) = (t : ℂ) := by
      rw [← Complex.ofReal_sum]
      simp
    rw [hi]
  have he : HasDerivAt (fun t : ℝ => Complex.exp ((∑ q, (v q : ℂ)) + (t : ℂ)))
      (Complex.exp (∑ q, (v q : ℂ))) 0 := by
    have hd := (Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).const_add (∑ q, (v q : ℂ))
    simpa using hd.cexp
  have hprod := he.mul hf.hasDerivAt
  have hderiv : deriv (fun t : ℝ => g (WithLp.toLp 2 (fun q => v q + if q = i then t else 0))) 0 =
      Complex.exp (∑ q, (v q : ℂ)) * F (WithLp.toLp 2 v) +
      Complex.exp (∑ q, (v q : ℂ)) *
        deriv (fun t : ℝ => F (WithLp.toLp 2 (fun q => v q + if q = i then t else 0))) 0 := by
    have hfun : (fun t : ℝ => g (WithLp.toLp 2 (fun q => v q + if q = i then t else 0))) =
        (fun t : ℝ => Complex.exp ((∑ q, (v q : ℂ)) + (t : ℂ)) *
          F (WithLp.toLp 2 (fun q => v q + if q = i then t else 0))) := funext hline
    rw [hfun]
    convert hprod.deriv using 1 <;> simp [mul_comm]
  have hh := hW v i
  rw [hderiv] at hh
  change (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ))) =
      Complex.exp (∑ q, (v q : ℂ)) * F (WithLp.toLp 2 v) - _ at hh
  rw [hh]
  ring

#print axioms compactTest_singleton_factor
end PrimeShifts
