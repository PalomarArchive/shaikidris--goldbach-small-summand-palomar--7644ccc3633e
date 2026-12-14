module
public import MomentTailDerivative
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Order.Fin.Tuple
@[expose] public section
namespace PrimeShifts
open MeasureTheory Set Finset Filter
open scoped Topology

/-- Slice a multidimensional cumulative orthant at an arbitrary coordinate.
The inner integral retains all the other lower bounds. -/
theorem orthantCumulative_slice {n : ℕ} (f : (Fin (n+1) → ℝ) → ℝ)
    (hf : Integrable f) (v : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    orthantCumulative f v = ∫ x in Set.Ici (v i),
      ∫ z in Set.Ici (v ∘ i.succAbove), f (i.insertNth x z) := by
  classical
  set e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n+1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have hem : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm _
  have heπ : e ⁻¹' Set.Ici v = Set.Ici (v i) ×ˢ Set.Ici (v ∘ i.succAbove) := by
    ext p
    rcases p with ⟨x,z⟩
    simp only [e, Set.mem_preimage, Set.mem_Ici, Set.mem_prod, Pi.le_def,
      MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
      i.forall_iff_succAbove, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
      Function.comp_apply]
  have horth : orthantCumulative f v = ∫ u in Set.Ici v, f u := by
    unfold orthantCumulative
    rw [← MeasureTheory.integral_indicator measurableSet_Ici]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with u
    simp only [Set.indicator_apply, Set.mem_Ici, Pi.le_def]
  rw [horth, ← hem.map_eq, setIntegral_map_equiv, heπ, Measure.volume_eq_prod, setIntegral_prod]
  · apply setIntegral_congr_fun measurableSet_Ici
    intro x hx
    apply setIntegral_congr_fun measurableSet_Ici
    intro z hz
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  · have hfin : IntegrableOn f (Set.Ici v) := hf.integrableOn
    rwa [← hem.integrableOn_comp_preimage e.measurableEmbedding, heπ] at hfin

/-- Differentiating one orthant coordinate gives the negative marginal at the
face, provided the marginal is continuous and integrable. -/
theorem orthantCumulative_coordinate_deriv_of_marginal {n : ℕ}
    (f : (Fin (n+1) → ℝ) → ℝ) (hf : Integrable f)
    (v : Fin (n+1) → ℝ) (i : Fin (n+1))
    (hcont : Continuous (fun x : ℝ => ∫ z in Set.Ici (v ∘ i.succAbove), f (i.insertNth x z)))
    (hint : Integrable (fun x : ℝ => ∫ z in Set.Ici (v ∘ i.succAbove), f (i.insertNth x z))) :
    HasDerivAt (fun t : ℝ => orthantCumulative f (fun q => v q + if q = i then t else 0))
      (-(∫ z in Set.Ici (v ∘ i.succAbove), f (i.insertNth (v i) z))) 0 := by
  classical
  let g : ℝ → ℝ := fun x => ∫ z in Set.Ici (v ∘ i.succAbove), f (i.insertNth x z)
  have he (t : ℝ) : orthantCumulative f (fun q => v q + if q = i then t else 0) =
      ∫ x in Set.Ici (v i+t), g x := by
    rw [orthantCumulative_slice f hf _ i]
    have hremainder : (fun q => v q + if q = i then t else 0) ∘ i.succAbove = v ∘ i.succAbove := by
      funext q
      simp [Fin.succAbove_ne]
    simp only [ite_true, hremainder]
    rfl
  have hi : HasDerivAt (fun t : ℝ => v i+t) 1 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_add (v i)
  have hh := HasDerivAt.comp_of_eq 0 (upper_tail_hasDerivAt g hcont hint (v i)) hi (by simp)
  have heq : (fun t : ℝ => orthantCumulative f (fun q => v q + if q = i then t else 0)) =
      (fun t : ℝ => ∫ x in Set.Ici (v i+t), g x) := funext he
  rw [heq]
  simpa [g, Function.comp_def] using hh

#print axioms orthantCumulative_coordinate_deriv_of_marginal

#print axioms orthantCumulative_slice
end PrimeShifts
