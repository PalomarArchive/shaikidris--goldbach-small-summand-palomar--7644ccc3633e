module
public import MomentPairStageSmooth
@[expose] public section
namespace PrimeShifts
open MeasureTheory Finset
open scoped Topology ContDiff SchwartzMap

/-- The pair and singleton frequency multipliers commute as Schwartz maps. -/
theorem frequencyWeighted_pairWeighted_comm {m : ℕ}
    (W : 𝓢((Fin m → ℝ), ℂ)) (i a b : Fin m) :
    frequencyWeighted (pairWeighted W a b) i = pairWeighted (frequencyWeighted W i) a b := by
  ext y
  simp only [frequencyWeighted_apply, pairWeighted_apply]
  ring

/-- On a Schwartz Fourier representation, a coordinate boundary operator
commutes with a pair boundary integral. -/
theorem coordinateBoundary_pairBoundary_comm {m : ℕ}
    (W : 𝓢((Fin m → ℝ), ℂ)) (i a b : Fin m) :
    coordinateBoundaryOperator (pairBoundaryOperator (fourierPhaseEval W) a b) i =
      pairBoundaryOperator (coordinateBoundaryOperator (fourierPhaseEval W) i) a b := by
  rw [← fourierPhase_pairWeighted, ← fourierPhase_frequencyWeighted,
    ← fourierPhase_frequencyWeighted, ← fourierPhase_pairWeighted,
    frequencyWeighted_pairWeighted_comm]

/-- For smooth physical tests with a Schwartz Fourier representation, a
negative coordinate derivative commutes with a pair operator. -/
theorem negativeDerivative_physicalPair_comm {m : ℕ}
    (f : (Fin m → ℝ) → ℂ) (W : 𝓢((Fin m → ℝ), ℂ))
    (hf : ContDiff ℝ ∞ f) (hrep : fourierPhaseEval W = physicalDamp f)
    (i a b : Fin m) :
    negativeCoordinateDerivative (physicalPairOperator f a b) i =
      physicalPairOperator (negativeCoordinateDerivative f i) a b := by
  have hcomm := coordinateBoundary_pairBoundary_comm W i a b
  rw [hrep] at hcomm
  have hab := smooth_pair_first_stage f hf a b
  have hpair := physicalPairOperator_smooth_of_fourier f W hf hrep a b
  have hi := smooth_coordinate_line f hf i
  have hfi := negativeCoordinateDerivative_smooth f hf i
  have habi := smooth_pair_first_stage (negativeCoordinateDerivative f i) hfi a b
  rw [pairBoundaryOperator_physicalDamp f a b hab.1 hab.2,
    boundaryOperator_physicalDamp _ i (smooth_coordinate_line _ hpair i),
    boundaryOperator_physicalDamp f i hi,
    pairBoundaryOperator_physicalDamp _ a b habi.1 habi.2] at hcomm
  funext v
  have hv := congrFun hcomm v
  unfold physicalDamp at hv
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) hv

/-- The derivative commutes through every pair in a finite physical chain,
with all intermediate smoothness discharged from the same Schwartz weight. -/
theorem negativeDerivative_physicalPairs_comm {m : ℕ}
    (f : (Fin m → ℝ) → ℂ) (W : 𝓢((Fin m → ℝ), ℂ))
    (hf : ContDiff ℝ ∞ f) (hrep : fourierPhaseEval W = physicalDamp f)
    (i : Fin m) (ps : List (Fin m × Fin m)) :
    negativeCoordinateDerivative (physicalPairOperators f ps) i =
      physicalPairOperators (negativeCoordinateDerivative f i) ps := by
  induction ps generalizing f W with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    have hnext : fourierPhaseEval (pairWeighted W a b) =
        physicalDamp (physicalPairOperator f a b) := by
      rw [fourierPhase_pairWeighted, hrep]
      exact pairBoundaryOperator_physicalDamp f a b
        (smooth_pair_first_stage f hf a b).1 (smooth_pair_first_stage f hf a b).2
    have hs := physicalPairOperator_smooth_of_fourier f W hf hrep a b
    simp only [physicalPairOperators]
    rw [ih _ _ hs hnext, negativeDerivative_physicalPair_comm f W hf hrep i a b]

#print axioms negativeDerivative_physicalPairs_comm
end PrimeShifts
