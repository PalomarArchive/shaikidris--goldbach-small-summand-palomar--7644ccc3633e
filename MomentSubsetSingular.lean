module
public import MomentSingularTailBridge
public import Mathlib.Data.Finset.Sort
@[expose] public section
namespace PrimeShifts
open Finset

/-- The uniform singular-series estimate written for a set of distinct signed
shifts, with the exact reduced-class probability used in (A.3). -/
theorem subset_singular_series_uniform_tail (j : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset ℤ) (hcard : S.card = j) (D : ℤ) (K : ℕ),
      (∀ a ∈ S, a ≠ 0) → 1 ≤ D → (∀ a ∈ S, |a| ≤ D) → 3 ≤ K →
      Real.log (2*(D:ℝ)) ≤ A*K →
      ∃ e : ℂ, ‖e‖ ≤ C / Real.log K ∧
        let h : Fin j → ℤ := S.orderEmbOfFin hcard
        let W := ∏ p ∈ primeCutoff K, p
        (∏' p : ℕ, singularPrimeFactor j h p) =
          (((((reducedShiftClasses W).filter
            (fun x => ∀ a ∈ S, shiftGoodInClass W x a)).card : ℂ) / (W.totient : ℂ)) *
            (∏ p ∈ primeCutoff K, (p:ℂ) / ((p:ℂ)-1)) ^ j) * (1+e) := by
  classical
  obtain ⟨C,hC,htail⟩ := singular_series_reduced_class_uniform_tail j A hA
  refine ⟨C,hC,?_⟩
  intro S hcard D K hnz hD hbound hK hscale
  let h : Fin j → ℤ := S.orderEmbOfFin hcard
  have hmem (i : Fin j) : h i ∈ S := S.orderEmbOfFin_mem hcard i
  obtain ⟨e,he,heq⟩ := htail h D K (fun i => hnz _ (hmem i)) hD
    (fun i => hbound _ (hmem i)) hK hscale
  refine ⟨e,he,?_⟩
  have hvalues : shiftValues h = S := by
    exact S.image_orderEmbOfFin_univ hcard
  have hfilter (W : ℕ) : (reducedShiftClasses W).filter
      (fun x => ∀ i, shiftGoodInClass W x (h i)) =
      (reducedShiftClasses W).filter (fun x => ∀ a ∈ S, shiftGoodInClass W x a) := by
    apply Finset.filter_congr
    intro x hx
    constructor
    · intro hh a ha
      have ha' : a ∈ (Finset.univ.image h) := by simpa [h] using ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha'
      exact hh i
    · intro hh i
      exact hh _ (hmem i)
  dsimp only at heq ⊢
  rw [hvalues, hcard, hfilter] at heq
  exact heq

#print axioms subset_singular_series_uniform_tail
end PrimeShifts
