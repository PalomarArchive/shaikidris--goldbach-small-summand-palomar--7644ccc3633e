module
public import MomentFourierShared
@[expose] public section
namespace PrimeShifts
open MeasureTheory Filter
open scoped SchwartzMap Topology

/-- Multiplying the Fourier weight by one frequency coordinate preserves the
Schwartz class. -/
noncomputable def frequencyWeighted {m : ℕ} (W : 𝓢((Fin m → ℝ), ℂ)) (i : Fin m) :
    𝓢((Fin m → ℝ), ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun y : Fin m → ℝ => 1 + Complex.I * (y i : ℂ)) W

theorem frequencyWeighted_apply {m : ℕ} (W : 𝓢((Fin m → ℝ), ℂ)) (i : Fin m)
    (y : Fin m → ℝ) : frequencyWeighted W i y = (1 + Complex.I * (y i : ℂ)) * W y := by
  have hc : (fun y : Fin m → ℝ => (y i : ℂ)).HasTemperateGrowth := by
    exact (Complex.ofRealCLM.comp (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ)).hasTemperateGrowth
  have ht : (fun y : Fin m → ℝ => (1 : ℂ) + Complex.I * (y i : ℂ)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (1 : ℂ)).add ((Function.HasTemperateGrowth.const Complex.I).mul hc)
  simp [frequencyWeighted, SchwartzMap.smulLeftCLM_apply_apply ht]

/-- A vanishing singleton face persists after multiplying by another
coordinate factor, because the face identity holds on the whole positive orthant. -/
theorem singleton_face_mul_other {m : ℕ} (W : 𝓢((Fin m → ℝ), ℂ))
    (i j : Fin m) (hij : i ≠ j)
    (hzero : ∀ v : Fin m → ℝ, (∀ q, 0 ≤ v q) → v i = 0 →
      (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ))) = 0) :
    ∀ v : Fin m → ℝ, (∀ q, 0 ≤ v q) → v i = 0 →
      (∫ y, (coordinateModulation v y * frequencyWeighted W j y) * (1 + Complex.I * (y i : ℂ))) = 0 := by
  intro v hv hi
  let W' := frequencyWeighted W i
  let G : (Fin m → ℝ) → ℂ := fun x => ∫ y, coordinateModulation x y * W' y
  have hG (x : Fin m → ℝ) (hx : ∀ q, 0 ≤ x q) (hxi : x i = 0) : G x = 0 := by
    dsimp [G, W']
    have he : (∫ y, coordinateModulation x y * frequencyWeighted W i y) =
        (∫ y, (coordinateModulation x y * W y) * (1 + Complex.I * (y i : ℂ))) := by
      apply integral_congr_ae
      filter_upwards with y
      rw [frequencyWeighted_apply]
      ring
    rw [he]
    exact hzero x hx hxi
  have hline : (fun t : ℝ => G (fun q => v q + if q = j then t else 0)) =ᶠ[𝓝[Set.Ici (0:ℝ)] 0] (fun _ => (0:ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply hG
    · intro q
      by_cases hq : q = j
      · subst q
        simp only [ite_true]
        exact add_nonneg (hv j) ht
      · simp [hq, hv q]
    · simp [hi, hij]
  have hderiv : deriv (fun t : ℝ => G (fun q => v q + if q = j then t else 0)) 0 = 0 := by
    have hh : HasDerivWithinAt (fun t : ℝ => G (fun q => v q + if q = j then t else 0)) 0 (Set.Ici 0) 0 := by
      apply (hasDerivAt_const (0:ℝ) (0:ℂ)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem hline
      exact Set.self_mem_Ici
    exact hh.deriv_eq_zero (uniqueDiffWithinAt_Ici 0)
  have hf := singleton_factor_from_representation G W' (fun _ => rfl) v j
  rw [hG v hv hi, hderiv, sub_self] at hf
  calc
    _ = ∫ y, (coordinateModulation v y * W' y) * (1 + Complex.I * (y j : ℂ)) := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [W', frequencyWeighted_apply]
      ring
    _ = 0 := hf

/-- Any finite product of other singleton factors preserves the vanishing face. -/
theorem singleton_face_mul_finset {m : ℕ} (W : 𝓢((Fin m → ℝ), ℂ))
    (i : Fin m) (S : Finset (Fin m)) (hi : i ∉ S)
    (hzero : ∀ v : Fin m → ℝ, (∀ q, 0 ≤ v q) → v i = 0 →
      (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ))) = 0) :
    ∃ V : 𝓢((Fin m → ℝ), ℂ),
      (∀ y, V y = (∏ j ∈ S, (1 + Complex.I * (y j : ℂ))) * W y) ∧
      ∀ v : Fin m → ℝ, (∀ q, 0 ≤ v q) → v i = 0 →
        (∫ y, (coordinateModulation v y * V y) * (1 + Complex.I * (y i : ℂ))) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨W, by simp, hzero⟩
  | @insert j S hj ih =>
    have hij : i ≠ j := by intro he; subst j; exact hi (by simp)
    have hiS : i ∉ S := by intro h; exact hi (by simp [h])
    obtain ⟨V,hV,hcancel⟩ := ih hiS
    refine ⟨frequencyWeighted V j, ?_, singleton_face_mul_other V i j hij hcancel⟩
    intro y
    rw [frequencyWeighted_apply, hV, Finset.prod_insert hj]
    ring

#print axioms frequencyWeighted_apply
#print axioms singleton_face_mul_finset

#print axioms singleton_face_mul_other
end PrimeShifts
