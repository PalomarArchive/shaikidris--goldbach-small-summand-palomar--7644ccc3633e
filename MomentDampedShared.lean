module
public import MomentFourierShared
public import MomentDampedBoundary
@[expose] public section
namespace PrimeShifts
open MeasureTheory
open scoped SchwartzMap ContDiff

/-- A weight from the divisor-correlation damping formula also represents
the exponentially rescaled test with the unit-frequency phase. -/
theorem damped_representation_to_unit {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ) (W : 𝓢((Fin m → ℝ), ℂ))
    (hrep : ∀ x : Fin m → ℝ,
      F (WithLp.toLp 2 x) = ∫ y : Fin m → ℝ,
        Complex.exp ((-(∑ i, (x i : ℂ))) -
          ((inner ℝ (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin m))
            (WithLp.toLp 2 x) : ℝ) : ℂ) * Complex.I) * W y) :
    ∀ x : Fin m → ℝ,
      Complex.exp (∑ i, (x i : ℂ)) * F (WithLp.toLp 2 x) =
        ∫ y, coordinateModulation x y * W y := by
  intro x
  rw [hrep x, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [← mul_assoc, ← Complex.exp_add]
  unfold coordinateModulation
  congr 2
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  push_cast
  have hs : (∑ q, (y q : ℂ) * (x q : ℂ)) = ∑ q, (x q : ℂ) * (y q : ℂ) := by
    apply Finset.sum_congr rfl
    intro q hq
    ring
  rw [hs]
  ring

/-- The singleton damping cancellation holds for the same weight appearing
in the divisor-correlation representation, with no weight reselection. -/
theorem compactTest_given_weight_singleton {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ) (hsmooth : ContDiff ℝ ∞ F)
    (W : 𝓢((Fin m → ℝ), ℂ))
    (hrep : ∀ x : Fin m → ℝ,
      F (WithLp.toLp 2 x) = ∫ y : Fin m → ℝ,
        Complex.exp ((-(∑ i, (x i : ℂ))) -
          ((inner ℝ (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin m))
            (WithLp.toLp 2 x) : ℝ) : ℂ) * Complex.I) * W y) :
    ∀ (v : Fin m → ℝ) (i : Fin m),
      (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ))) =
      -(Complex.exp (∑ q, (v q : ℂ)) *
        deriv (fun t : ℝ => F (WithLp.toLp 2 (fun q => v q + if q = i then t else 0))) 0) := by
  classical
  let G : EuclideanSpace ℝ (Fin m) → ℂ := fun z =>
    Complex.exp (∑ q, Complex.ofRealCLM (z q)) * F z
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
      G (WithLp.toLp 2 (fun q => v q + if q = i then t else 0)) =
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
  have hderiv : deriv (fun t : ℝ => G (WithLp.toLp 2 (fun q => v q + if q = i then t else 0))) 0 =
      Complex.exp (∑ q, (v q : ℂ)) * F (WithLp.toLp 2 v) +
      Complex.exp (∑ q, (v q : ℂ)) *
        deriv (fun t : ℝ => F (WithLp.toLp 2 (fun q => v q + if q = i then t else 0))) 0 := by
    have hfun : (fun t : ℝ => G (WithLp.toLp 2 (fun q => v q + if q = i then t else 0))) =
        (fun t : ℝ => Complex.exp ((∑ q, (v q : ℂ)) + (t : ℂ)) *
          F (WithLp.toLp 2 (fun q => v q + if q = i then t else 0))) := funext hline
    rw [hfun]
    convert hprod.deriv using 1 <;> simp [mul_comm]
  have hh := singleton_factor_from_representation
    (fun x : Fin m → ℝ => Complex.exp (∑ q, (x q : ℂ)) * F (WithLp.toLp 2 x))
    W (damped_representation_to_unit F W hrep) v i
  change (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ))) =
    G (WithLp.toLp 2 v) - deriv (fun t : ℝ => G (WithLp.toLp 2 (fun q => v q + if q = i then t else 0))) 0 at hh
  rw [hderiv] at hh
  change (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ))) =
      Complex.exp (∑ q, (v q : ℂ)) * F (WithLp.toLp 2 v) - _ at hh
  rw [hh]
  ring


#print axioms compactTest_given_weight_singleton
#print axioms damped_representation_to_unit
end PrimeShifts
