module
public import MomentDiagonalTranslations
public import Mathlib.MeasureTheory.Integral.Marginal
@[expose] public section
namespace PrimeShifts
open MeasureTheory Set Finset Filter
open scoped Topology ENNReal

/-- Nonnegative version of coordinate translations. -/
noncomputable def coordinateLTranslationChain {j : ℕ} (F : (Fin j → ℝ) → ℝ≥0∞) :
    List (Fin j) → (Fin j → ℝ) → ℝ≥0∞
  | [] => F
  | i::is => fun v => ∫⁻ x : ℝ in Set.Ioi 0,
      coordinateLTranslationChain F is (fun q => v q + if q = i then x else 0)

/-- A duplicate-free translation list integrates exactly its coordinates in
the finite marginal, provided those coordinates start at zero. -/
theorem coordinateLTranslationChain_eq_marginal {j : ℕ}
    (F : (Fin j → ℝ) → ℝ≥0∞) (hF : Measurable F)
    (is : List (Fin j)) (hn : is.Nodup) (v : Fin j → ℝ)
    (hv : ∀ i ∈ is, v i = 0) :
    coordinateLTranslationChain F is v =
      MeasureTheory.lmarginal (fun _ : Fin j => (volume : Measure ℝ).restrict (Set.Ioi 0)) is.toFinset F v := by
  classical
  induction is generalizing v with
  | nil => simp [coordinateLTranslationChain]
  | cons i is ih =>
    have hni : i ∉ is := (List.nodup_cons.mp hn).1
    have htail : is.Nodup := (List.nodup_cons.mp hn).2
    have hv0 : v i = 0 := hv i (by simp)
    have hi : i ∉ is.toFinset := by simpa using hni
    simp only [coordinateLTranslationChain, List.toFinset_cons]
    rw [MeasureTheory.lmarginal_insert F hF hi v]
    apply lintegral_congr_ae
    filter_upwards with x
    let z : Fin j → ℝ := fun q => v q + if q = i then x else 0
    have hz : ∀ q ∈ is, z q = 0 := by
      intro q hq
      have hqi : q ≠ i := by
        intro he
        subst q
        exact hni hq
      simp [z,hqi,hv q (by simp [hq])]
    have he : z = Function.update v i x := by
      funext q
      by_cases hqi : q = i
      · subst q
        simp [z,hv0]
      · simp [z,hqi]
    rw [ih htail z hz, he]

/-- Translating all coordinates from zero is the positive-orthant integral. -/
theorem coordinateLTranslationChain_univ {j : ℕ}
    (F : (Fin j → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    coordinateLTranslationChain F (Finset.univ : Finset (Fin j)).toList (fun _ => 0) =
      ∫⁻ v : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)), F v := by
  classical
  rw [coordinateLTranslationChain_eq_marginal F hF _ (Finset.nodup_toList _) _ (by simp)]
  simp only [Finset.toList_toFinset, MeasureTheory.lmarginal_univ]
  rw [MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]

#print axioms coordinateLTranslationChain_eq_marginal
#print axioms coordinateLTranslationChain_univ
end PrimeShifts
