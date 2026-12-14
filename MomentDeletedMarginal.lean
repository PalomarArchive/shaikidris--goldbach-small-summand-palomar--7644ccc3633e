module
public import MomentMixedDiagonalTranslations
public import MomentOrthantSlice
@[expose] public section
namespace PrimeShifts
open MeasureTheory Set Finset Filter
open scoped Topology ContDiff

/-- Fixing the last lower bound at zero turns the higher-dimensional
cumulative test into the cumulative test of its positive-coordinate marginal. -/
theorem orthant_cumulative_snoc_zero_eq_marginal {n : ℕ}
    (f : (Fin (n+1) → ℝ) → ℝ) (hf : Integrable f) (v : Fin n → ℝ) :
    orthantCumulative f (Fin.snoc (α := fun _ => ℝ) v 0) =
      orthantCumulative (fun z : Fin n → ℝ => ∫ x in Set.Ici (0:ℝ), f (Fin.snoc z x)) v := by
  classical
  let i : Fin (n+1) := Fin.last n
  let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n+1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have hem : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm _
  have hfull : Integrable (fun p : ℝ × (Fin n → ℝ) => f (Fin.snoc p.2 p.1))
      (Measure.prod (volume : Measure ℝ) (volume : Measure (Fin n → ℝ))) := by
    have hh := (hem.integrable_comp_emb e.measurableEmbedding).2 hf
    simpa [Measure.volume_eq_prod, Function.comp_def, e, i, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Fin.insertNth_last'] using hh
  have hrestr : Integrable (fun p : ℝ × (Fin n → ℝ) => f (Fin.snoc p.2 p.1))
      ((volume.restrict (Set.Ici (0:ℝ))).prod (volume.restrict (Set.Ici v))) :=
    hfull.mono_measure (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
  have hslice := orthantCumulative_slice f hf (Fin.snoc (α := fun _ => ℝ) v 0) i
  have hlast : (Fin.snoc (α := fun _ => ℝ) v 0) i = 0 := by simp [i]
  have hrest : (Fin.snoc (α := fun _ => ℝ) v 0) ∘ i.succAbove = v := by
    funext q
    simp [i, Fin.succAbove_last]
  rw [hlast,hrest] at hslice
  have hslice' : orthantCumulative f (Fin.snoc (α := fun _ => ℝ) v 0) =
      ∫ x in Set.Ici (0:ℝ), ∫ z in Set.Ici v, f (Fin.snoc z x) := by
    convert hslice using 1
    apply integral_congr_ae
    filter_upwards with x
    apply integral_congr_ae
    filter_upwards with z
    simp [i, Fin.insertNth_last']
  rw [hslice',integral_integral_swap hrestr]
  unfold orthantCumulative
  rw [← MeasureTheory.integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Set.indicator_apply,Set.mem_Ici,Pi.le_def]

/-- The positive last-coordinate marginal of an integrable test is integrable. -/
theorem positive_snoc_marginal_integrable {n : ℕ}
    (f : (Fin (n+1) → ℝ) → ℝ) (hf : Integrable f) :
    Integrable (fun z : Fin n → ℝ => ∫ x in Set.Ici (0:ℝ), f (Fin.snoc z x)) := by
  let i : Fin (n+1) := Fin.last n
  let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n+1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have hem : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm _
  have hfull : Integrable (fun p : ℝ × (Fin n → ℝ) => f (Fin.snoc p.2 p.1))
      (Measure.prod (volume : Measure ℝ) (volume : Measure (Fin n → ℝ))) := by
    have hh := (hem.integrable_comp_emb e.measurableEmbedding).2 hf
    simpa [Measure.volume_eq_prod, Function.comp_def, e, i, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Fin.insertNth_last'] using hh
  have hrestr : Integrable (fun p : ℝ × (Fin n → ℝ) => f (Fin.snoc p.2 p.1))
      ((volume.restrict (Set.Ici (0:ℝ))).prod volume) :=
    hfull.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  exact hrestr.integral_prod_right

/-- The deleted cumulative is itself the cumulative of the original
integrand plus the positive last-coordinate marginal. -/
theorem deleted_cumulative_eq_cumulative_sum {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (g : (Fin (n+1) → ℝ) → ℝ)
    (hf : Integrable f) (hg : Integrable g) (v : Fin n → ℝ) :
    orthantCumulative f v + orthantCumulative g (Fin.snoc v 0) =
      orthantCumulative (fun z => f z + ∫ x in Set.Ici (0:ℝ), g (Fin.snoc z x)) v := by
  rw [orthant_cumulative_snoc_zero_eq_marginal g hg]
  have hm := positive_snoc_marginal_integrable g hg
  unfold orthantCumulative
  have hfi : Integrable (fun u => if ∀ i, v i ≤ u i then f u else 0) := by
    convert hf.indicator (measurableSet_Ici : MeasurableSet (Set.Ici v)) using 1
    funext u
    simp [Set.indicator_apply,Set.mem_Ici,Pi.le_def]
  have hmi : Integrable (fun u => if ∀ i, v i ≤ u i then (∫ x in Set.Ici (0:ℝ), g (Fin.snoc u x)) else 0) := by
    convert hm.indicator (measurableSet_Ici : MeasurableSet (Set.Ici v)) using 1
    funext u
    simp [Set.indicator_apply,Set.mem_Ici,Pi.le_def]
  rw [← integral_add hfi hmi]
  apply integral_congr_ae
  filter_upwards with z
  split_ifs <;> simp_all

#print axioms deleted_cumulative_eq_cumulative_sum
#print axioms positive_snoc_marginal_integrable
#print axioms orthant_cumulative_snoc_zero_eq_marginal
end PrimeShifts
