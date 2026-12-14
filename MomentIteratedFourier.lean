module
public import MomentListBlocks
public import MomentDampedShared
@[expose] public section
namespace PrimeShifts
open MeasureTheory
open scoped SchwartzMap

noncomputable def fourierPhaseEval {m : ℕ} (W : 𝓢((Fin m → ℝ), ℂ)) (v : Fin m → ℝ) : ℂ :=
  ∫ y, coordinateModulation v y * W y

noncomputable def coordinateBoundaryOperator {m : ℕ}
    (G : (Fin m → ℝ) → ℂ) (i : Fin m) (v : Fin m → ℝ) : ℂ :=
  G v - deriv (fun t : ℝ => G (fun q => v q + if q = i then t else 0)) 0

noncomputable def coordinateBoundaryOperators {m : ℕ}
    (G : (Fin m → ℝ) → ℂ) : List (Fin m) → (Fin m → ℝ) → ℂ
  | [] => G
  | i :: is => coordinateBoundaryOperators (coordinateBoundaryOperator G i) is

/-- A frequency multiplier is the value-minus-derivative operator on its
Fourier representation, using the same Schwartz weight. -/
theorem fourierPhase_frequencyWeighted {m : ℕ} (W : 𝓢((Fin m → ℝ), ℂ))
    (i : Fin m) :
    fourierPhaseEval (frequencyWeighted W i) = coordinateBoundaryOperator (fourierPhaseEval W) i := by
  funext v
  have h := singleton_factor_from_representation (fourierPhaseEval W) W (fun _ => rfl) v i
  change (∫ y, coordinateModulation v y * frequencyWeighted W i y) =
    fourierPhaseEval W v - deriv (fun t : ℝ => fourierPhaseEval W (fun q => v q + if q = i then t else 0)) 0
  rw [← h]
  apply integral_congr_ae
  filter_upwards with y
  rw [frequencyWeighted_apply]
  ring

/-- Every finite product of frequency factors equals the iterated coordinate
operator on the common Fourier representation. -/
theorem fourierPhase_singletonWeights {m : ℕ} (W : 𝓢((Fin m → ℝ), ℂ))
    (is : List (Fin m)) :
    fourierPhaseEval (singletonWeights W is) = coordinateBoundaryOperators (fourierPhaseEval W) is := by
  induction is generalizing W with
  | nil => rfl
  | cons i is ih =>
    simp only [singletonWeights, coordinateBoundaryOperators, ih, fourierPhase_frequencyWeighted]

/-- The product integral has the same finite-order derivative representation. -/
theorem fourier_product_factors_eq_operators {m : ℕ} (W : 𝓢((Fin m → ℝ), ℂ))
    (is : List (Fin m)) (v : Fin m → ℝ) :
    (∫ y, coordinateModulation v y * W y *
      (is.map fun i => 1 + Complex.I * (y i : ℂ)).prod) =
      coordinateBoundaryOperators (fourierPhaseEval W) is v := by
  have hh := congrFun (fourierPhase_singletonWeights W is) v
  change (∫ y, coordinateModulation v y * singletonWeights W is y) = _ at hh
  calc
    _ = ∫ y, coordinateModulation v y * singletonWeights W is y := by
      apply integral_congr_ae
      filter_upwards with y
      rw [singletonWeights_apply]
      ring
    _ = _ := hh

/-- The actual damped correlation weight yields all finite-order coordinate
operators of the exponentially rescaled test without reselecting the weight. -/
theorem damped_fourier_product_factors {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ) (W : 𝓢((Fin m → ℝ), ℂ))
    (hrep : ∀ x : Fin m → ℝ,
      F (WithLp.toLp 2 x) = ∫ y : Fin m → ℝ,
        Complex.exp ((-(∑ i, (x i : ℂ))) -
          ((inner ℝ (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin m))
            (WithLp.toLp 2 x) : ℝ) : ℂ) * Complex.I) * W y)
    (is : List (Fin m)) (v : Fin m → ℝ) :
    (∫ y, coordinateModulation v y * W y *
      (is.map fun i => 1 + Complex.I * (y i : ℂ)).prod) =
      coordinateBoundaryOperators
        (fun x => Complex.exp (∑ i, (x i : ℂ)) * F (WithLp.toLp 2 x)) is v := by
  have he : fourierPhaseEval W =
      (fun x => Complex.exp (∑ i, (x i : ℂ)) * F (WithLp.toLp 2 x)) := by
    funext x
    exact (damped_representation_to_unit F W hrep x).symm
  rw [fourier_product_factors_eq_operators, he]

#print axioms damped_fourier_product_factors

#print axioms fourierPhase_frequencyWeighted
#print axioms fourierPhase_singletonWeights
#print axioms fourier_product_factors_eq_operators
end PrimeShifts
