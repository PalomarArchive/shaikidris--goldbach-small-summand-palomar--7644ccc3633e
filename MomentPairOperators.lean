module
public import MomentIteratedFourier
@[expose] public section
namespace PrimeShifts
open MeasureTheory Filter Finset
open scoped SchwartzMap Topology

/-- A pair block acts by two coordinate boundary operators followed by a
positive Laplace integral. -/
noncomputable def pairBoundaryOperator {m : ℕ}
    (G : (Fin m → ℝ) → ℂ) (a b : Fin m) (v : Fin m → ℝ) : ℂ :=
  ∫ x : ℝ in Set.Ioi 0, Complex.exp ((-2*x : ℝ) : ℂ) *
    coordinateBoundaryOperator (coordinateBoundaryOperator G a) b
      (fun q => v q + (if q = a then x else 0) + (if q = b then x else 0))

noncomputable def pairBoundaryOperators {m : ℕ}
    (G : (Fin m → ℝ) → ℂ) : List (Fin m × Fin m) → (Fin m → ℝ) → ℂ
  | [] => G
  | (a,b) :: ps => pairBoundaryOperators (pairBoundaryOperator G a b) ps

/-- Fubini and Fourier differentiation give the actual pair multiplier as a
Laplace operator on the same Fourier representation. -/
theorem fourierPhase_pairWeighted {m : ℕ} (W : 𝓢((Fin m → ℝ), ℂ))
    (a b : Fin m) :
    fourierPhaseEval (pairWeighted W a b) = pairBoundaryOperator (fourierPhaseEval W) a b := by
  funext v
  have hderiv : fourierPhaseEval (frequencyWeighted (frequencyWeighted W a) b) =
      coordinateBoundaryOperator (coordinateBoundaryOperator (fourierPhaseEval W) a) b := by
    rw [fourierPhase_frequencyWeighted, fourierPhase_frequencyWeighted]
  change (∫ y, coordinateModulation v y * pairWeighted W a b y) = _
  calc
    _ = ∫ y, ∫ x : ℝ in Set.Ioi 0,
        lightPairLaplaceIntegrand (shiftedFrequencyWeight W v) a b y x := by
      apply integral_congr_ae
      filter_upwards with y
      rw [pairWeighted_apply]
      simp only [lightPairLaplaceIntegrand, shiftedFrequencyWeight_apply]
      rw [integral_const_mul, integral_const_mul, pair_laplace_reciprocal]
      simp only [pairFrequency, div_eq_mul_inv]
      ring
    _ = ∫ x : ℝ in Set.Ioi 0, ∫ y,
        lightPairLaplaceIntegrand (shiftedFrequencyWeight W v) a b y x :=
      lightPairLaplace_fourier_swap (shiftedFrequencyWeight W v) a b
    _ = pairBoundaryOperator (fourierPhaseEval W) a b v := by
      unfold pairBoundaryOperator
      apply integral_congr_ae
      filter_upwards with x
      rw [← hderiv]
      change (∫ y, lightPairLaplaceIntegrand (shiftedFrequencyWeight W v) a b y x) =
        Complex.exp ((-2*x : ℝ) : ℂ) *
          (∫ y, coordinateModulation
            (fun q => v q + (if q = a then x else 0) + (if q = b then x else 0)) y *
            frequencyWeighted (frequencyWeighted W a) b y)
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      simp only [lightPairLaplaceIntegrand, shiftedFrequencyWeight_apply, frequencyWeighted_apply]
      have hp := modulation_pair_laplace v y a b x
      linear_combination ((1 + Complex.I * (y a : ℂ)) * (1 + Complex.I * (y b : ℂ)) * W y) * hp

/-- Iterating the pair multiplier keeps every intermediate weight Schwartz;
all Laplace/Fourier swaps are justified by the one-pair theorem. -/
theorem fourierPhase_pairWeights {m : ℕ} (W : 𝓢((Fin m → ℝ), ℂ))
    (ps : List (Fin m × Fin m)) :
    fourierPhaseEval (pairWeights W ps) = pairBoundaryOperators (fourierPhaseEval W) ps := by
  induction ps generalizing W with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    simp only [pairWeights, pairBoundaryOperators, ih, fourierPhase_pairWeighted]

/-- All finite pair factors of the damped correlation integral are represented
by the corresponding nested Laplace and coordinate operators. -/
theorem damped_fourier_pair_factors {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ) (W : 𝓢((Fin m → ℝ), ℂ))
    (hrep : ∀ x : Fin m → ℝ,
      F (WithLp.toLp 2 x) = ∫ y : Fin m → ℝ,
        Complex.exp ((-(∑ i, (x i : ℂ))) -
          ((inner ℝ (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin m))
            (WithLp.toLp 2 x) : ℝ) : ℂ) * Complex.I) * W y)
    (ps : List (Fin m × Fin m)) (v : Fin m → ℝ) :
    (∫ y, coordinateModulation v y * W y *
      (ps.map fun p => pairFrequency p.1 p.2 y).prod) =
      pairBoundaryOperators
        (fun x => Complex.exp (∑ i, (x i : ℂ)) * F (WithLp.toLp 2 x)) ps v := by
  have he : fourierPhaseEval W =
      (fun x => Complex.exp (∑ i, (x i : ℂ)) * F (WithLp.toLp 2 x)) := by
    funext x
    exact (damped_representation_to_unit F W hrep x).symm
  have hh := congrFun (fourierPhase_pairWeights W ps) v
  rw [he] at hh
  change (∫ y, coordinateModulation v y * pairWeights W ps y) = _ at hh
  calc
    _ = ∫ y, coordinateModulation v y * pairWeights W ps y := by
      apply integral_congr_ae
      filter_upwards with y
      rw [pairWeights_apply]
      ring
    _ = _ := hh

#print axioms fourierPhase_pairWeighted
#print axioms fourierPhase_pairWeights
#print axioms damped_fourier_pair_factors
end PrimeShifts
