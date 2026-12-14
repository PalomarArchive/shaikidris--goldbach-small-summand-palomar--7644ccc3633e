module
public import MomentTranslationPositive
@[expose] public section
namespace PrimeShifts
open MeasureTheory Set Finset
open scoped Topology ContDiff SchwartzMap

/-- Integrate a function while successively translating one coordinate. -/
noncomputable def coordinateTranslationChain {j : ℕ} (F : (Fin j → ℝ) → ℂ) :
    List (Fin j) → (Fin j → ℝ) → ℂ
  | [] => F
  | i::is => fun v => ∫ x : ℝ in Set.Ioi 0,
      coordinateTranslationChain F is (fun q => v q + if q = i then x else 0)

/-- Starting at a diagonal vector, paired translations keep both coordinate
blocks equal and reduce to ordinary single-coordinate translations. -/
theorem pairedTranslations_eq_coordinateTranslations {j : ℕ}
    (f : (Fin j → ℝ) → ℝ) (is : List (Fin j)) (v : Fin (j+j) → ℝ)
    (hv : ∀ q : Fin j, v (Fin.castAdd j q) = v (Fin.natAdd j q)) :
    pairTranslationChain (fun u : Fin (j+j) → ℝ =>
      (f (fun q => u (Fin.castAdd j q)) : ℂ) *
      (f (fun q => u (Fin.natAdd j q)) : ℂ))
      (is.map fun i => (Fin.castAdd j i, Fin.natAdd j i)) v =
      coordinateTranslationChain (fun u => (f u : ℂ)^2) is
        (fun q => v (Fin.castAdd j q)) := by
  induction is generalizing v with
  | nil =>
    simp only [List.map_nil, pairTranslationChain, coordinateTranslationChain, sq]
    have he : (fun q : Fin j => v (Fin.natAdd j q)) =
        (fun q : Fin j => v (Fin.castAdd j q)) := funext (fun q => (hv q).symm)
    rw [he]
  | cons i is ih =>
    simp only [List.map_cons, pairTranslationChain, coordinateTranslationChain]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    let z : Fin (j+j) → ℝ := fun q => v q + (if q = Fin.castAdd j i then x else 0) +
      (if q = Fin.natAdd j i then x else 0)
    have hl (q : Fin j) : z (Fin.castAdd j q) = v (Fin.castAdd j q) + if q = i then x else 0 := by
      have hne : Fin.castAdd j q ≠ Fin.natAdd j i := by
        intro he
        have h := congrArg Fin.val he
        simp only [Fin.val_castAdd, Fin.val_natAdd] at h
        omega
      simp only [z, hne, ite_false, add_zero, Fin.castAdd_inj]
    have hr (q : Fin j) : z (Fin.natAdd j q) = v (Fin.natAdd j q) + if q = i then x else 0 := by
      have hne : Fin.natAdd j q ≠ Fin.castAdd j i := by
        intro he
        have h := congrArg Fin.val he
        simp only [Fin.val_castAdd, Fin.val_natAdd] at h
        omega
      simp only [z, hne, ite_false, add_zero, Fin.natAdd_inj]
    have hz : ∀ q : Fin j, z (Fin.castAdd j q) = z (Fin.natAdd j q) := by
      intro q
      rw [hl, hr, hv q]
    have hh := ih z hz
    simpa only [hl] using hh

/-- The canonical paired translations reduce to integrating one j-coordinate
function, with the product becoming the square of the canonical integrand. -/
theorem canonical_diagonal_translations_reduce (M j : ℕ) (w χ : ℝ → ℝ) :
    pairTranslationChain (fun u : Fin (j+j) → ℝ =>
      (lightTruncatedSimplexIntegrand M j w χ (fun q => u (Fin.castAdd j q)) : ℂ) *
      (lightTruncatedSimplexIntegrand M j w χ (fun q => u (Fin.natAdd j q)) : ℂ))
      (diagonalPairList j) (fun _ => 0) =
    coordinateTranslationChain (fun u => (lightTruncatedSimplexIntegrand M j w χ u : ℂ)^2)
      (Finset.univ : Finset (Fin j)).toList (fun _ => 0) := by
  exact pairedTranslations_eq_coordinateTranslations
    (lightTruncatedSimplexIntegrand M j w χ) (Finset.univ : Finset (Fin j)).toList (fun _ => 0)
      (fun _ => rfl)

#print axioms pairedTranslations_eq_coordinateTranslations
#print axioms canonical_diagonal_translations_reduce
end PrimeShifts
