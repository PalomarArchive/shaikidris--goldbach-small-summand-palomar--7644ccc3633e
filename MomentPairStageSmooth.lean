module
public import MomentPhaseSmooth
@[expose] public section
namespace PrimeShifts
open MeasureTheory Filter Finset
open scoped SchwartzMap ContDiff Topology

/-- A physical test represented by a Schwartz Fourier weight remains smooth
after applying one physical pair operator. -/
theorem physicalPairOperator_smooth_of_fourier {m : ℕ}
    (f : (Fin m → ℝ) → ℂ) (W : 𝓢((Fin m → ℝ), ℂ))
    (hf : ContDiff ℝ ∞ f) (hrep : fourierPhaseEval W = physicalDamp f)
    (a b : Fin m) : ContDiff ℝ ∞ (physicalPairOperator f a b) := by
  obtain ⟨ha,hb⟩ := smooth_pair_first_stage f hf a b
  have he := fourierPhase_pairWeighted W a b
  rw [hrep, pairBoundaryOperator_physicalDamp f a b ha hb] at he
  have hident : physicalPairOperator f a b = fun v =>
      Complex.exp (-(∑ q, (v q : ℂ))) * fourierPhaseEval (pairWeighted W a b) v := by
    funext v
    rw [he]
    unfold physicalDamp
    rw [← mul_assoc, ← Complex.exp_add]
    simp
  rw [hident]
  have hphase := fourierPhaseEval_smooth (pairWeighted W a b)
  have hsum : ContDiff ℝ ∞ (fun v : Fin m → ℝ => ∑ q, (v q : ℂ)) := by
    apply ContDiff.sum
    intro q hq
    exact Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin m => ℝ) q)
  have hexp : ContDiff ℝ ∞ (fun v : Fin m → ℝ => Complex.exp (-(∑ q, (v q : ℂ)))) :=
    hsum.neg.cexp
  exact hexp.mul hphase

/-- A Schwartz Fourier representation discharges all stagewise derivative
hypotheses for any finite sequence of physical pair operators. -/
theorem physicalPairDifferentiable_of_schwartz {m : ℕ}
    (f : (Fin m → ℝ) → ℂ) (W : 𝓢((Fin m → ℝ), ℂ))
    (hf : ContDiff ℝ ∞ f) (hrep : fourierPhaseEval W = physicalDamp f)
    (ps : List (Fin m × Fin m)) : physicalPairDifferentiable f ps := by
  induction ps generalizing f W with
  | nil => trivial
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    have ⟨ha,hb⟩ := smooth_pair_first_stage f hf a b
    have hsmooth := physicalPairOperator_smooth_of_fourier f W hf hrep a b
    have hnew := fourierPhase_pairWeighted W a b
    rw [hrep, pairBoundaryOperator_physicalDamp f a b ha hb] at hnew
    exact ⟨ha,hb,ih (physicalPairOperator f a b) (pairWeighted W a b) hsmooth hnew⟩

/-- The stagewise differentiability required for the canonical diagonal
kernel follows from the original smooth test and its Schwartz representation. -/
theorem physicalPairDifferentiable_of_damped_test {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ) (W : 𝓢((Fin m → ℝ), ℂ))
    (hF : ContDiff ℝ ∞ F)
    (hrep : ∀ x : Fin m → ℝ,
      F (WithLp.toLp 2 x) = ∫ y : Fin m → ℝ,
        Complex.exp ((-(∑ i, (x i : ℂ))) -
          ((inner ℝ (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin m))
            (WithLp.toLp 2 x) : ℝ) : ℂ) * Complex.I) * W y)
    (ps : List (Fin m × Fin m)) :
    physicalPairDifferentiable (fun x => F (WithLp.toLp 2 x)) ps := by
  have hf : ContDiff ℝ ∞ (fun x : Fin m → ℝ => F (WithLp.toLp 2 x)) := hF.comp PiLp.contDiff_toLp
  have he : fourierPhaseEval W = physicalDamp (fun x => F (WithLp.toLp 2 x)) := by
    funext x
    exact (damped_representation_to_unit F W hrep x).symm
  exact physicalPairDifferentiable_of_schwartz _ W hf he ps

/-- The full diagonal Fourier coefficient equals the physical mixed-derivative
integral for any smooth damped test, with no extra stagewise assumption. -/
theorem diagonal_kernel_eq_physical_of_smooth {j : ℕ}
    (F : EuclideanSpace ℝ (Fin (j+j)) → ℂ) (W : 𝓢((Fin (j+j) → ℝ), ℂ))
    (hF : ContDiff ℝ ∞ F)
    (hrep : ∀ x : Fin (j+j) → ℝ,
      F (WithLp.toLp 2 x) = ∫ y : Fin (j+j) → ℝ,
        Complex.exp ((-(∑ i, (x i : ℂ))) -
          ((inner ℝ (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (j+j)))
            (WithLp.toLp 2 x) : ℝ) : ℂ) * Complex.I) * W y)
    (h : Fin j → ℤ) (hh : Function.Injective h) :
    (∫ y, W y * repeatedCoordinateKernel (Fin.append h h) y) =
      physicalPairOperators (fun x => F (WithLp.toLp 2 x)) (diagonalPairList j) (fun _ => 0) :=
  diagonal_kernel_eq_physical F W hrep h hh
    (physicalPairDifferentiable_of_damped_test F W hF hrep (diagonalPairList j))

#print axioms diagonal_kernel_eq_physical_of_smooth

#print axioms physicalPairOperator_smooth_of_fourier
#print axioms physicalPairDifferentiable_of_schwartz
#print axioms physicalPairDifferentiable_of_damped_test
end PrimeShifts
