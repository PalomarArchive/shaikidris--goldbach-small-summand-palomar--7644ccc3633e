module
public import MomentPairTempered
@[expose] public section
namespace PrimeShifts
open MeasureTheory Filter Finset
open scoped SchwartzMap Topology

noncomputable def singletonWeights {m : ℕ} (W : 𝓢((Fin m → ℝ), ℂ)) :
    List (Fin m) → 𝓢((Fin m → ℝ), ℂ)
  | [] => W
  | a :: as => singletonWeights (frequencyWeighted W a) as

theorem singletonWeights_apply {m : ℕ} (W : 𝓢((Fin m → ℝ), ℂ))
    (as : List (Fin m)) (y : Fin m → ℝ) :
    singletonWeights W as y = (as.map fun a => 1 + Complex.I * (y a : ℂ)).prod * W y := by
  induction as generalizing W with
  | nil => simp [singletonWeights]
  | cons a as ih =>
    simp only [singletonWeights, ih, frequencyWeighted_apply, List.map_cons, List.prod_cons]
    ring

theorem singleton_face_singleton_list {m : ℕ} (as : List (Fin m))
    (i : Fin m) (havoid : ∀ a ∈ as, i ≠ a) (W : 𝓢((Fin m → ℝ), ℂ))
    (hzero : ∀ v : Fin m → ℝ, (∀ q, 0 ≤ v q) → v i = 0 →
      (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ))) = 0) :
    ∀ v : Fin m → ℝ, (∀ q, 0 ≤ v q) → v i = 0 →
      (∫ y, (coordinateModulation v y * singletonWeights W as y) * (1 + Complex.I * (y i : ℂ))) = 0 := by
  induction as generalizing W with
  | nil => simpa [singletonWeights] using hzero
  | cons a as ih =>
    have ha := havoid a (by simp)
    have hrest : ∀ q ∈ as, i ≠ q := by
      intro q hq
      exact havoid q (by simp [hq])
    exact ih hrest (frequencyWeighted W a) (singleton_face_mul_other W i a ha hzero)

theorem singleton_face_block_lists {m : ℕ}
    (W : 𝓢((Fin m → ℝ), ℂ)) (i : Fin m) (as : List (Fin m))
    (ha : ∀ a ∈ as, i ≠ a) (ps : List (Fin m × Fin m))
    (hp : ∀ p ∈ ps, i ≠ p.1 ∧ i ≠ p.2)
    (hzero : ∀ v : Fin m → ℝ, (∀ q, 0 ≤ v q) → v i = 0 →
      (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ))) = 0)
    (v : Fin m → ℝ) (hv : ∀ q, 0 ≤ v q) (hvi : v i = 0) :
    (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ)) *
      (as.map fun a => 1 + Complex.I * (y a : ℂ)).prod *
      (ps.map fun p => pairFrequency p.1 p.2 y).prod) = 0 := by
  have hz := singleton_face_pair_list ps i hp (singletonWeights W as)
    (singleton_face_singleton_list as i ha W hzero) v hv hvi
  have he : (∫ y, (coordinateModulation v y * pairWeights (singletonWeights W as) ps y) *
      (1 + Complex.I * (y i : ℂ))) =
      (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ)) *
        (as.map fun a => 1 + Complex.I * (y a : ℂ)).prod *
        (ps.map fun p => pairFrequency p.1 p.2 y).prod) := by
    apply integral_congr_ae
    filter_upwards with y
    rw [pairWeights_apply, singletonWeights_apply]
    ring
  rwa [he] at hz

#print axioms singleton_face_block_lists
end PrimeShifts
