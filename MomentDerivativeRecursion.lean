module
public import MomentDiagonalPermutation
public import MomentOrthantTensor
public import MomentPositiveCongruence
public import Mathlib.Data.List.FinRange
@[expose] public section
namespace PrimeShifts
open Finset
open scoped ContDiff SchwartzMap

/-- A derivative in a tail coordinate commutes with fixing the head. -/
theorem negativeDerivative_cons {n : ℕ} (F : (Fin (n+1) → ℝ) → ℂ)
    (x : ℝ) (i : Fin n) (v : Fin n → ℝ) :
    negativeCoordinateDerivative (fun z => F (Fin.cons x z)) i v =
      negativeCoordinateDerivative F i.succ (Fin.cons x v) := by
  classical
  unfold negativeCoordinateDerivative
  congr 1
  have he : (fun t : ℝ => Fin.cons x (fun q => v q + if q = i then t else 0)) =
      (fun t : ℝ => fun q => (Fin.cons x v : Fin (n+1) → ℝ) q + if q = i.succ then t else 0) := by
    funext t q
    refine Fin.cases ?_ (fun r => ?_) q
    · have hz : (0 : Fin (n+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
      simp [hz]
    · simp
  have hf : (fun t : ℝ => F (Fin.cons x (fun q => v q + if q = i then t else 0))) =
      (fun t : ℝ => F (fun q => (Fin.cons x v : Fin (n+1) → ℝ) q + if q = i.succ then t else 0)) := by
    funext t
    exact congrArg F (congrFun he t)
  rw [hf]

/-- A list of tail derivatives commutes with fixing the head coordinate. -/
theorem negativeDerivativeList_cons {n : ℕ} (F : (Fin (n+1) → ℝ) → ℂ)
    (x : ℝ) (is : List (Fin n)) :
    negativeDerivativeList (fun z => F (Fin.cons x z)) is =
      (fun z => negativeDerivativeList F (is.map Fin.succ) (Fin.cons x z)) := by
  induction is generalizing F with
  | nil => rfl
  | cons i is ih =>
    simp only [negativeDerivativeList, List.map_cons]
    have he : negativeCoordinateDerivative (fun z => F (Fin.cons x z)) i =
        fun z => negativeCoordinateDerivative F i.succ (Fin.cons x z) := by
      funext z
      exact negativeDerivative_cons F x i z
    rw [he]
    exact ih _

/-- The standard derivative list and the dimension-recursive mixed derivative
are the same operator, for every function. -/
theorem negativeDerivativeList_finRange_eq_all (n : ℕ)
    (F : (Fin n → ℝ) → ℂ) (v : Fin n → ℝ) :
    negativeDerivativeList F (List.finRange n) v = allNegativeCoordinates n F v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ]
    simp only [negativeDerivativeList, allNegativeCoordinates]
    have h := negativeDerivativeList_cons (negativeCoordinateDerivative F 0) (v 0) (List.finRange n)
    have h' := congrFun h (Fin.tail v)
    have hv : Fin.cons (v 0) (Fin.tail v) = v := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]
    rw [hv] at h'
    rw [← h']
    exact ih _ _

/-- The canonical pair derivative stage is the complete mixed derivative. -/
theorem diagonal_pair_derivative_all {j : ℕ}
    (f : (Fin (j+j) → ℝ) → ℂ) (W : 𝓢((Fin (j+j) → ℝ), ℂ))
    (hf : ContDiff ℝ ∞ f) (hrep : fourierPhaseEval W = physicalDamp f)
    (v : Fin (j+j) → ℝ) :
    pairDerivativeChain f (diagonalPairList j) v = allNegativeCoordinates (j+j) f v := by
  have hp : ((Finset.univ : Finset (Fin (j+j))).toList).Perm (List.finRange (j+j)) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).2
    intro a
    simp [List.mem_finRange]
  have he := pairDerivativeChain_perm f W hf hrep (diagonalPairList j)
    (List.finRange (j+j)) ((diagonal_pairs_perm_univ j).trans hp)
  rw [he]
  exact negativeDerivativeList_finRange_eq_all _ _ _

/-- Agreement on the positive orthant is preserved by any finite list of
coordinate derivatives at positive points. -/
theorem negativeDerivativeList_congr_positive {m : ℕ}
    (F G : (Fin m → ℝ) → ℂ)
    (h : ∀ u, (∀ q, 0 < u q) → F u = G u)
    (is : List (Fin m)) (v : Fin m → ℝ) (hv : ∀ q, 0 < v q) :
    negativeDerivativeList F is v = negativeDerivativeList G is v := by
  induction is generalizing F G with
  | nil => exact h v hv
  | cons i is ih =>
    have hnext : ∀ u, (∀ q, 0 < u q) →
        negativeCoordinateDerivative F i u = negativeCoordinateDerivative G i u := by
      intro u hu
      exact negativeCoordinateDerivative_congr_positive F G h u hu i
    exact ih _ _ hnext

/-- At a positive point, the full diagonal derivative of any compact Fourier
extension matching the paired canonical test is the product of its original
integrands. -/
theorem canonical_diagonal_full_derivative {j : ℕ} (M : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (F : (Fin (j+j) → ℝ) → ℂ) (W : 𝓢((Fin (j+j) → ℝ), ℂ))
    (hF : ContDiff ℝ ∞ F) (hrep : fourierPhaseEval W = physicalDamp F)
    (hmatch : ∀ v : Fin (j+j) → ℝ, (∀ q, 0 ≤ v q) → F v =
      ((orthantCumulative (lightTruncatedSimplexIntegrand M j w χ) (fun q => v (Fin.castAdd j q)) *
        orthantCumulative (lightTruncatedSimplexIntegrand M j w χ) (fun q => v (Fin.natAdd j q)) : ℝ) : ℂ))
    (v : Fin (j+j) → ℝ) (hv : ∀ q, 0 < v q) :
    pairDerivativeChain F (diagonalPairList j) v =
      (lightTruncatedSimplexIntegrand M j w χ (fun q => v (Fin.castAdd j q)) : ℂ) *
      (lightTruncatedSimplexIntegrand M j w χ (fun q => v (Fin.natAdd j q)) : ℂ) := by
  let G : (Fin (j+j) → ℝ) → ℂ := fun v =>
      ((orthantCumulative (lightTruncatedSimplexIntegrand M j w χ) (fun q => v (Fin.castAdd j q)) *
        orthantCumulative (lightTruncatedSimplexIntegrand M j w χ) (fun q => v (Fin.natAdd j q)) : ℝ) : ℂ)
  have hp : ∀ u : Fin (j+j) → ℝ, (∀ q, 0 < u q) → F u = G u := by
    intro u hu
    exact hmatch u (fun q => (hu q).le)
  rw [diagonal_pair_derivative_all F W hF hrep v,
    ← negativeDerivativeList_finRange_eq_all (j+j) F v]
  rw [negativeDerivativeList_congr_positive F G hp (List.finRange (j+j)) v hv,
    negativeDerivativeList_finRange_eq_all]
  exact canonical_paired_all_derivatives M j w χ ρ r hw hwcompact hχ hcut hvanish v

#print axioms canonical_diagonal_full_derivative
#print axioms diagonal_pair_derivative_all
end PrimeShifts
