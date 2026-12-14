module
public import MomentPairDerivativeCommute
@[expose] public section
namespace PrimeShifts
open MeasureTheory Set Finset
open scoped Topology ContDiff SchwartzMap

/-- Pair multipliers commute on Schwartz weights. -/
theorem pairWeighted_comm {m : ℕ} (W : 𝓢((Fin m → ℝ), ℂ)) (a b c d : Fin m) :
    pairWeighted (pairWeighted W a b) c d = pairWeighted (pairWeighted W c d) a b := by
  ext y
  simp only [pairWeighted_apply]
  ring

/-- Pair operators commute on smooth physical tests with a common Schwartz
Fourier representation. -/
theorem physicalPairOperator_comm {m : ℕ}
    (f : (Fin m → ℝ) → ℂ) (W : 𝓢((Fin m → ℝ), ℂ))
    (hf : ContDiff ℝ ∞ f) (hrep : fourierPhaseEval W = physicalDamp f)
    (a b c d : Fin m) :
    physicalPairOperator (physicalPairOperator f a b) c d =
      physicalPairOperator (physicalPairOperator f c d) a b := by
  have hleft : fourierPhaseEval (pairWeighted (pairWeighted W a b) c d) =
      pairBoundaryOperator (pairBoundaryOperator (fourierPhaseEval W) a b) c d := by
    rw [fourierPhase_pairWeighted, fourierPhase_pairWeighted]
  have hright : fourierPhaseEval (pairWeighted (pairWeighted W c d) a b) =
      pairBoundaryOperator (pairBoundaryOperator (fourierPhaseEval W) c d) a b := by
    rw [fourierPhase_pairWeighted, fourierPhase_pairWeighted]
  have hc : pairBoundaryOperator (pairBoundaryOperator (fourierPhaseEval W) a b) c d =
      pairBoundaryOperator (pairBoundaryOperator (fourierPhaseEval W) c d) a b := by
    rw [← hleft, ← hright, pairWeighted_comm]
  rw [hrep] at hc
  have hab := smooth_pair_first_stage f hf a b
  have hcd := smooth_pair_first_stage f hf c d
  have hsab := physicalPairOperator_smooth_of_fourier f W hf hrep a b
  have hscd := physicalPairOperator_smooth_of_fourier f W hf hrep c d
  have hpab := smooth_pair_first_stage (physicalPairOperator f a b) hsab c d
  have hpcd := smooth_pair_first_stage (physicalPairOperator f c d) hscd a b
  rw [pairBoundaryOperator_physicalDamp f a b hab.1 hab.2,
    pairBoundaryOperator_physicalDamp f c d hcd.1 hcd.2,
    pairBoundaryOperator_physicalDamp _ c d hpab.1 hpab.2,
    pairBoundaryOperator_physicalDamp _ a b hpcd.1 hpcd.2] at hc
  funext v
  have hv := congrFun hc v
  unfold physicalDamp at hv
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) hv

/-- A pair can be moved across a finite chain of pair operators. -/
theorem physicalPairOperators_move_front {m : ℕ}
    (f : (Fin m → ℝ) → ℂ) (W : 𝓢((Fin m → ℝ), ℂ))
    (hf : ContDiff ℝ ∞ f) (hrep : fourierPhaseEval W = physicalDamp f)
    (a b : Fin m) (ps : List (Fin m × Fin m)) :
    physicalPairOperators (physicalPairOperator f a b) ps =
      physicalPairOperator (physicalPairOperators f ps) a b := by
  induction ps generalizing f W with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨c,d⟩
    have hn : fourierPhaseEval (pairWeighted W c d) =
        physicalDamp (physicalPairOperator f c d) := by
      rw [fourierPhase_pairWeighted, hrep]
      exact pairBoundaryOperator_physicalDamp f c d
        (smooth_pair_first_stage f hf c d).1 (smooth_pair_first_stage f hf c d).2
    have hs := physicalPairOperator_smooth_of_fourier f W hf hrep c d
    simp only [physicalPairOperators]
    rw [physicalPairOperator_comm f W hf hrep a b c d]
    exact ih _ _ hs hn

/-- Remove the derivatives from a list of pairs. -/
noncomputable def pairDerivativeChain {m : ℕ} (f : (Fin m → ℝ) → ℂ) :
    List (Fin m × Fin m) → (Fin m → ℝ) → ℂ
  | [] => f
  | (a,b)::ps => pairDerivativeChain
      (negativeCoordinateDerivative (negativeCoordinateDerivative f a) b) ps

/-- The translation/integration part of a list of pair operators. -/
noncomputable def pairTranslationChain {m : ℕ} (f : (Fin m → ℝ) → ℂ) :
    List (Fin m × Fin m) → (Fin m → ℝ) → ℂ
  | [] => f
  | (a,b)::ps => fun v => ∫ x : ℝ in Set.Ioi 0,
      pairTranslationChain f ps
        (fun q => v q + (if q = a then x else 0) + (if q = b then x else 0))

/-- All coordinate derivatives can be moved ahead of all pair translations,
without unproved differentiation-under-integral assumptions. -/
theorem physicalPairOperators_separate {m : ℕ}
    (f : (Fin m → ℝ) → ℂ) (W : 𝓢((Fin m → ℝ), ℂ))
    (hf : ContDiff ℝ ∞ f) (hrep : fourierPhaseEval W = physicalDamp f)
    (ps : List (Fin m × Fin m)) :
    physicalPairOperators f ps = pairTranslationChain (pairDerivativeChain f ps) ps := by
  induction ps generalizing f W with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    let df := negativeCoordinateDerivative (negativeCoordinateDerivative f a) b
    have hfa := negativeCoordinateDerivative_smooth f hf a
    have hdf : ContDiff ℝ ∞ df := negativeCoordinateDerivative_smooth _ hfa b
    have hrepA : fourierPhaseEval (frequencyWeighted W a) =
        physicalDamp (negativeCoordinateDerivative f a) := by
      rw [fourierPhase_frequencyWeighted, hrep]
      exact boundaryOperator_physicalDamp f a (smooth_coordinate_line f hf a)
    have hrepAB : fourierPhaseEval (frequencyWeighted (frequencyWeighted W a) b) =
        physicalDamp df := by
      rw [fourierPhase_frequencyWeighted, hrepA]
      exact boundaryOperator_physicalDamp _ b (smooth_coordinate_line _ hfa b)
    have hmove := physicalPairOperators_move_front f W hf hrep a b ps
    have hdA := negativeDerivative_physicalPairs_comm f W hf hrep a ps
    have hdB := negativeDerivative_physicalPairs_comm (negativeCoordinateDerivative f a)
      (frequencyWeighted W a) hfa hrepA b ps
    have hsep := ih df (frequencyWeighted (frequencyWeighted W a) b) hdf hrepAB
    simp only [physicalPairOperators, pairDerivativeChain, pairTranslationChain]
    rw [hmove]
    unfold physicalPairOperator
    rw [hdA, hdB, hsep]

#print axioms physicalPairOperators_separate
end PrimeShifts
