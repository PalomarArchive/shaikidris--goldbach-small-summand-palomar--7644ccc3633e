module
public import MomentPairFaceCancel
@[expose] public section
namespace PrimeShifts
open MeasureTheory Filter Finset
open scoped SchwartzMap Topology

/-- The pair denominator has a temperate inverse, so it acts on Schwartz weights. -/
theorem pair_inverse_temperate {m : ℕ} (a b : Fin m) :
    (fun y : Fin m → ℝ => (((1 + Complex.I * (y a : ℂ)) +
      (1 + Complex.I * (y b : ℂ)))⁻¹)).HasTemperateGrowth := by
  let f : (Fin m → ℝ) → ℝ := fun y => (y a + y b) / 2
  have hf : f.HasTemperateGrowth := by
    dsimp [f]
    have ht := ((1/2 : ℝ) • ((ContinuousLinearMap.proj a : (Fin m → ℝ) →L[ℝ] ℝ) +
      (ContinuousLinearMap.proj b : (Fin m → ℝ) →L[ℝ] ℝ))).hasTemperateGrowth
    convert ht using 1 <;> ext y <;> simp <;> ring
  have hbase : (fun t : ℝ => (1 + ‖t‖ ^ 2) ^ (-1 : ℝ)).HasTemperateGrowth :=
    Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (-1)
  have hb := hbase.comp hf
  have hb' : (fun y => (((1 + (f y)^2)⁻¹ : ℝ) : ℂ)).HasTemperateGrowth := by
    have hh := Complex.hasTemperateGrowth_ofReal.comp hb
    simpa [Function.comp_def, Real.rpow_neg_one, Real.norm_eq_abs, sq_abs] using hh
  have hc : (fun y => ((f y : ℝ) : ℂ)).HasTemperateGrowth := Complex.hasTemperateGrowth_ofReal.comp hf
  have ht : (fun y => ((1:ℂ)/2) * (1 - Complex.I * (f y : ℂ)) *
      (((1 + (f y)^2)⁻¹ : ℝ) : ℂ)).HasTemperateGrowth := by
    exact ((Function.HasTemperateGrowth.const ((1:ℂ)/2)).mul
      ((Function.HasTemperateGrowth.const (1:ℂ)).sub
        ((Function.HasTemperateGrowth.const Complex.I).mul hc))).mul hb'
  convert ht using 1
  funext y
  dsimp [f]
  have hden : (1 + ((y a + y b) / 2)^2 : ℝ) ≠ 0 := by positivity
  have hz : ((1 + Complex.I * (y a : ℂ)) + (1 + Complex.I * (y b : ℂ))) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
  have hdenC : (1 + (((y a + y b) / 2 : ℝ) : ℂ)^2) ≠ 0 := by exact_mod_cast hden
  push_cast at hdenC ⊢
  field_simp [hz, hdenC]
  ring_nf
  simp [Complex.I_sq]
  have hx : (4 + (y a : ℂ) * (y b : ℂ) * 2 + (y a : ℂ)^2 + (y b : ℂ)^2) ≠ 0 := by
    intro he
    apply hdenC
    linear_combination (1/4 : ℂ) * he
  field_simp [hx]
  ring

noncomputable def pairFrequency {m : ℕ} (a b : Fin m) (y : Fin m → ℝ) : ℂ :=
  ((1 + Complex.I * (y a : ℂ)) * (1 + Complex.I * (y b : ℂ))) /
    ((1 + Complex.I * (y a : ℂ)) + (1 + Complex.I * (y b : ℂ)))

theorem pairFrequency_temperate {m : ℕ} (a b : Fin m) :
    (pairFrequency a b).HasTemperateGrowth := by
  have hc (q : Fin m) : (fun y : Fin m → ℝ => (1:ℂ) + Complex.I * (y q : ℂ)).HasTemperateGrowth := by
    have hq : (fun y : Fin m → ℝ => (y q : ℂ)).HasTemperateGrowth :=
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj q : (Fin m → ℝ) →L[ℝ] ℝ)).hasTemperateGrowth
    exact (Function.HasTemperateGrowth.const (1:ℂ)).add ((Function.HasTemperateGrowth.const Complex.I).mul hq)
  have ht := ((hc a).mul (hc b)).mul (pair_inverse_temperate a b)
  change (fun y : Fin m → ℝ => ((1 + Complex.I * (y a : ℂ)) *
    (1 + Complex.I * (y b : ℂ))) *
    (((1 + Complex.I * (y a : ℂ)) + (1 + Complex.I * (y b : ℂ)))⁻¹)).HasTemperateGrowth
  exact ht

noncomputable def pairWeighted {m : ℕ} (W : 𝓢((Fin m → ℝ), ℂ)) (a b : Fin m) :
    𝓢((Fin m → ℝ), ℂ) := SchwartzMap.smulLeftCLM ℂ (pairFrequency a b) W

theorem pairWeighted_apply {m : ℕ} (W : 𝓢((Fin m → ℝ), ℂ)) (a b : Fin m)
    (y : Fin m → ℝ) : pairWeighted W a b y = pairFrequency a b y * W y := by
  simp [pairWeighted, SchwartzMap.smulLeftCLM_apply_apply (pairFrequency_temperate a b)]

theorem singleton_face_pair_weighted {m : ℕ} (W : 𝓢((Fin m → ℝ), ℂ))
    (i a b : Fin m) (hia : i ≠ a) (hib : i ≠ b)
    (hzero : ∀ v : Fin m → ℝ, (∀ q, 0 ≤ v q) → v i = 0 →
      (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ))) = 0) :
    ∀ v : Fin m → ℝ, (∀ q, 0 ≤ v q) → v i = 0 →
      (∫ y, (coordinateModulation v y * pairWeighted W a b y) * (1 + Complex.I * (y i : ℂ))) = 0 := by
  intro v hv hvi
  have hz := singleton_face_pair_kernel_zero W i a b hia hib hzero v hv hvi
  have he : (∫ y, (coordinateModulation v y * pairWeighted W a b y) * (1 + Complex.I * (y i : ℂ))) =
      (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ)) * pairFrequency a b y) := by
    apply integral_congr_ae
    filter_upwards with y
    rw [pairWeighted_apply]
    ring
  rw [he]
  exact hz

noncomputable def pairWeights {m : ℕ} (W : 𝓢((Fin m → ℝ), ℂ)) :
    List (Fin m × Fin m) → 𝓢((Fin m → ℝ), ℂ)
  | [] => W
  | (a,b) :: ps => pairWeights (pairWeighted W a b) ps

theorem pairWeights_apply {m : ℕ} (W : 𝓢((Fin m → ℝ), ℂ))
    (ps : List (Fin m × Fin m)) (y : Fin m → ℝ) :
    pairWeights W ps y = (ps.map fun p => pairFrequency p.1 p.2 y).prod * W y := by
  induction ps generalizing W with
  | nil => simp [pairWeights]
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    simp only [pairWeights, ih, pairWeighted_apply, List.map_cons, List.prod_cons]
    ring

/-- Any finite sequence of pair factors away from a singleton preserves its
face cancellation, with each intermediate weight still Schwartz. -/
theorem singleton_face_pair_list {m : ℕ} (ps : List (Fin m × Fin m))
    (i : Fin m) (havoid : ∀ p ∈ ps, i ≠ p.1 ∧ i ≠ p.2)
    (W : 𝓢((Fin m → ℝ), ℂ))
    (hzero : ∀ v : Fin m → ℝ, (∀ q, 0 ≤ v q) → v i = 0 →
      (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ))) = 0) :
    ∀ v : Fin m → ℝ, (∀ q, 0 ≤ v q) → v i = 0 →
      (∫ y, (coordinateModulation v y * pairWeights W ps y) * (1 + Complex.I * (y i : ℂ))) = 0 := by
  induction ps generalizing W with
  | nil => simpa [pairWeights] using hzero
  | cons p ps ih =>
    obtain ⟨ha,hb⟩ := havoid p (by simp)
    have hrest : ∀ q ∈ ps, i ≠ q.1 ∧ i ≠ q.2 := by
      intro q hq
      exact havoid q (by simp [hq])
    exact ih hrest (pairWeighted W p.1 p.2)
      (singleton_face_pair_weighted W i p.1 p.2 ha hb hzero)

/-- Simultaneous cancellation under all other singleton factors and an
arbitrary finite list of pair factors. -/
theorem singleton_face_all_small_blocks {m : ℕ}
    (W : 𝓢((Fin m → ℝ), ℂ)) (i : Fin m) (S : Finset (Fin m)) (hi : i ∉ S)
    (ps : List (Fin m × Fin m)) (havoid : ∀ p ∈ ps, i ≠ p.1 ∧ i ≠ p.2)
    (hzero : ∀ v : Fin m → ℝ, (∀ q, 0 ≤ v q) → v i = 0 →
      (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ))) = 0)
    (v : Fin m → ℝ) (hv : ∀ q, 0 ≤ v q) (hvi : v i = 0) :
    (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ)) *
      (∏ j ∈ S, (1 + Complex.I * (y j : ℂ))) *
      (ps.map fun p => pairFrequency p.1 p.2 y).prod) = 0 := by
  obtain ⟨V,hV,hcancel⟩ := singleton_face_mul_finset W i S hi hzero
  have hz := singleton_face_pair_list ps i havoid V hcancel v hv hvi
  have he : (∫ y, (coordinateModulation v y * pairWeights V ps y) *
      (1 + Complex.I * (y i : ℂ))) =
      (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ)) *
        (∏ j ∈ S, (1 + Complex.I * (y j : ℂ))) *
        (ps.map fun p => pairFrequency p.1 p.2 y).prod) := by
    apply integral_congr_ae
    filter_upwards with y
    rw [pairWeights_apply, hV]
    ring
  rwa [he] at hz

#print axioms singleton_face_all_small_blocks

#print axioms singleton_face_pair_list
#print axioms pairWeights_apply

#print axioms singleton_face_pair_weighted

#print axioms pair_inverse_temperate
end PrimeShifts
