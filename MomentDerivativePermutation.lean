module
public import MomentPairTranslationChain
@[expose] public section
namespace PrimeShifts
open MeasureTheory Set Finset
open scoped Topology ContDiff SchwartzMap

/-- Apply negative coordinate derivatives in list order. -/
noncomputable def negativeDerivativeList {m : ℕ} (f : (Fin m → ℝ) → ℂ) :
    List (Fin m) → (Fin m → ℝ) → ℂ
  | [] => f
  | i::is => negativeDerivativeList (negativeCoordinateDerivative f i) is

/-- The same Schwartz frequency weight represents each successive physical
derivative, and all intermediate derivatives remain smooth. -/
theorem negativeDerivativeList_rep {m : ℕ} (f : (Fin m → ℝ) → ℂ)
    (W : 𝓢((Fin m → ℝ), ℂ)) (hf : ContDiff ℝ ∞ f)
    (hrep : fourierPhaseEval W = physicalDamp f) (is : List (Fin m)) :
    ContDiff ℝ ∞ (negativeDerivativeList f is) ∧
    fourierPhaseEval (singletonWeights W is) = physicalDamp (negativeDerivativeList f is) := by
  induction is generalizing f W with
  | nil => exact ⟨hf,hrep⟩
  | cons i is ih =>
    have hs := negativeCoordinateDerivative_smooth f hf i
    have hr : fourierPhaseEval (frequencyWeighted W i) =
        physicalDamp (negativeCoordinateDerivative f i) := by
      rw [fourierPhase_frequencyWeighted, hrep]
      exact boundaryOperator_physicalDamp f i (smooth_coordinate_line f hf i)
    simpa only [negativeDerivativeList, singletonWeights] using ih _ _ hs hr

/-- Mixed coordinate derivatives of Schwartz-representable smooth tests are
independent of the order of the finite derivative list. -/
theorem negativeDerivativeList_perm {m : ℕ} (f : (Fin m → ℝ) → ℂ)
    (W : 𝓢((Fin m → ℝ), ℂ)) (hf : ContDiff ℝ ∞ f)
    (hrep : fourierPhaseEval W = physicalDamp f)
    (is js : List (Fin m)) (hp : is.Perm js) :
    negativeDerivativeList f is = negativeDerivativeList f js := by
  have hw : singletonWeights W is = singletonWeights W js := by
    ext y
    simp only [singletonWeights_apply]
    rw [(hp.map (fun i => 1 + Complex.I * (y i : ℂ))).prod_eq]
  have hi := (negativeDerivativeList_rep f W hf hrep is).2
  have hj := (negativeDerivativeList_rep f W hf hrep js).2
  rw [hw] at hi
  have he : physicalDamp (negativeDerivativeList f is) = physicalDamp (negativeDerivativeList f js) :=
    hi.symm.trans hj
  funext v
  have hv := congrFun he v
  unfold physicalDamp at hv
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) hv

/-- The derivative stage of a pair chain is the derivative list obtained by
flattening each ordered pair. -/
theorem pairDerivativeChain_eq_list {m : ℕ} (f : (Fin m → ℝ) → ℂ)
    (ps : List (Fin m × Fin m)) :
    pairDerivativeChain f ps = negativeDerivativeList f (ps.flatMap fun p => [p.1,p.2]) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    simpa [pairDerivativeChain, negativeDerivativeList] using
      ih (negativeCoordinateDerivative (negativeCoordinateDerivative f a) b)

/-- The physical pair chain's derivative stage may be reordered by any
permutation of its flattened coordinate list. -/
theorem pairDerivativeChain_perm {m : ℕ} (f : (Fin m → ℝ) → ℂ)
    (W : 𝓢((Fin m → ℝ), ℂ)) (hf : ContDiff ℝ ∞ f)
    (hrep : fourierPhaseEval W = physicalDamp f)
    (ps : List (Fin m × Fin m)) (is : List (Fin m))
    (hp : (ps.flatMap fun p => [p.1,p.2]).Perm is) :
    pairDerivativeChain f ps = negativeDerivativeList f is := by
  rw [pairDerivativeChain_eq_list]
  exact negativeDerivativeList_perm f W hf hrep _ _ hp

#print axioms negativeDerivativeList_perm
#print axioms pairDerivativeChain_perm
end PrimeShifts
