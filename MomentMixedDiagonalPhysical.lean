module
public import MomentMixedDiagonal
public import MomentMixedFaceTest
public import MomentPairStageSmooth
public import CorrelationGivenWeight
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped SchwartzMap ContDiff Topology

/-- The marked pair followed by the diagonal pairs of the remaining shifts. -/
noncomputable def markedDiagonalPairList (j : ℕ) :
    List (Fin ((1+1)+(j+j)) × Fin ((1+1)+(j+j))) :=
  (Fin.castAdd (j+j) (0 : Fin (1+1)), Fin.castAdd (j+j) (1 : Fin (1+1))) ::
    (Finset.univ : Finset (Fin j)).toList.map
      (fun i => (Fin.natAdd (1+1) (Fin.castAdd j i), Fin.natAdd (1+1) (Fin.natAdd j i)))

/-- The marked diagonal Fourier coefficient equals the iterated physical
pair operator for the same smooth test and damped Fourier weight. -/
theorem marked_diagonal_kernel_eq_physical {j : ℕ}
    (F : EuclideanSpace ℝ (Fin ((1+1)+(j+j))) → ℂ)
    (W : 𝓢((Fin ((1+1)+(j+j)) → ℝ), ℂ)) (hF : ContDiff ℝ ∞ F)
    (hrep : CorrelationDampedRep F W) (a : ℤ) (f : Fin j → ℤ)
    (hf : Function.Injective f) (ha : ∀ i, f i ≠ a) :
    (∫ y, W y * repeatedCoordinateKernel
      (Fin.append (fun _ : Fin (1+1) => a) (Fin.append f f)) y) =
      physicalPairOperators (fun x => F (WithLp.toLp 2 x)) (markedDiagonalPairList j) (fun _ => 0) := by
  have hp (y : Fin ((1+1)+(j+j)) → ℝ) :
      ((markedDiagonalPairList j).map fun p => pairFrequency p.1 p.2 y).prod =
      pairFrequency (Fin.castAdd (j+j) (0 : Fin (1+1))) (Fin.castAdd (j+j) (1 : Fin (1+1))) y *
      ∏ i : Fin j, pairFrequency (Fin.natAdd (1+1) (Fin.castAdd j i)) (Fin.natAdd (1+1) (Fin.natAdd j i)) y := by
    simp only [markedDiagonalPairList, List.map_cons, List.prod_cons, List.map_map, Function.comp_def, Finset.prod_map_toList]
  have hh := damped_pair_factors_eq_physical F W hrep (markedDiagonalPairList j)
    (physicalPairDifferentiable_of_damped_test F W hF hrep (markedDiagonalPairList j)) (fun _ => 0)
  have he : (∫ y, coordinateModulation (fun _ => 0) y * W y *
      ((markedDiagonalPairList j).map fun p => pairFrequency p.1 p.2 y).prod) =
      (∫ y, W y * repeatedCoordinateKernel (Fin.append (fun _ : Fin (1+1) => a) (Fin.append f f)) y) := by
    apply integral_congr_ae
    filter_upwards with y
    rw [hp, marked_diagonal_kernel_factor a f hf ha]
    simp [coordinateModulation]
  rw [he] at hh
  simpa [physicalDamp] using hh

/-- The actual mixed divisor test has one common weight for face
cancellation and the diagonal physical-operator identity. -/
theorem mixed_test_diagonal_physical (M j : ℕ)
    (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0) :
    ∃ (F : EuclideanSpace ℝ (Fin ((1+1)+(j+j))) → ℂ) (W : 𝓢((Fin ((1+1)+(j+j)) → ℝ), ℂ)),
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ CorrelationDampedRep F W ∧
      (∀ (L : ℝ), 0 < L → ∀ d : Fin ((1+1)+(j+j)) → ℕ,
        F (WithLp.toLp 2 (fun i => Real.log (d i) / L)) =
          ((correlationPairTest
            (correlationPairTest (fun d => G (Real.log (d 0) / L)) (fun d => G (Real.log (d 0) / L)))
            (correlationPairTest
              (fun d => truncatedCumulativeSimplexTest M w χ L j d + truncatedCumulativeSimplexTest M w χ L (j+1) (Fin.snoc d 1))
              (fun d => truncatedCumulativeSimplexTest M w χ L j d + truncatedCumulativeSimplexTest M w χ L (j+1) (Fin.snoc d 1))) d : ℝ) : ℂ)) ∧
      (∀ (a : ℤ) (f : Fin j → ℤ), Function.Injective f → (∀ i, f i ≠ a) →
        (∫ y, W y * repeatedCoordinateKernel (Fin.append (fun _ : Fin (1+1) => a) (Fin.append f f)) y) =
          physicalPairOperators (fun x => F (WithLp.toLp 2 x)) (markedDiagonalPairList j) (fun _ => 0)) ∧
      (∀ (v : Fin ((1+1)+(j+j)) → ℝ) (i : Fin j), (∀ q, 0 ≤ v q) →
        v (Fin.natAdd (1+1) (Fin.castAdd j i)) = 0 →
        (∫ y, (coordinateModulation v y * W y) *
          (1 + Complex.I * (y (Fin.natAdd (1+1) (Fin.castAdd j i)) : ℂ))) = 0) ∧
      (∀ (v : Fin ((1+1)+(j+j)) → ℝ) (i : Fin j), (∀ q, 0 ≤ v q) →
        v (Fin.natAdd (1+1) (Fin.natAdd j i)) = 0 →
        (∫ y, (coordinateModulation v y * W y) *
          (1 + Complex.I * (y (Fin.natAdd (1+1) (Fin.natAdd j i)) : ℂ))) = 0) := by
  obtain ⟨F,W,hF,hFc,hrep,_,hmatch,hl,hright⟩ :=
    exists_mixed_common_weight_faces M j j w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs
  exact ⟨F,W,hF,hFc,hrep,hmatch,fun a f hf ha => marked_diagonal_kernel_eq_physical F W hF hrep a f hf ha,hl,hright⟩

#print axioms mixed_test_diagonal_physical
#print axioms marked_diagonal_kernel_eq_physical
end PrimeShifts
