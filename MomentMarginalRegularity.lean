module
public import MomentOrthantSlice
@[expose] public section
namespace PrimeShifts
open MeasureTheory Set Finset
open scoped Topology ContDiff

/-- A compactly supported continuous test has a continuous, integrable
orthant marginal along any chosen coordinate. -/
theorem orthant_marginal_regular {n : ℕ} (f : (Fin (n+1) → ℝ) → ℝ)
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (v : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    Continuous (fun x : ℝ => ∫ z in Set.Ici (v ∘ i.succAbove), f (i.insertNth x z)) ∧
    Integrable (fun x : ℝ => ∫ z in Set.Ici (v ∘ i.succAbove), f (i.insertNth x z)) := by
  classical
  let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n+1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have hem : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm _
  have hins : Continuous (fun p : ℝ × (Fin n → ℝ) => (i.insertNth p.1 p.2 : Fin (n+1) → ℝ)) :=
    Continuous.finInsertNth (A := fun _ : Fin (n+1) => ℝ) i
      (f := fun p : ℝ × (Fin n → ℝ) => p.1)
      (g := fun p : ℝ × (Fin n → ℝ) => p.2) continuous_fst continuous_snd
  let proj : (Fin (n+1) → ℝ) → (Fin n → ℝ) := fun u => u ∘ i.succAbove
  have hproj : Continuous proj := by
    apply continuous_pi
    intro q
    exact continuous_apply (i.succAbove q)
  let K : Set (Fin n → ℝ) := proj '' tsupport f
  have hK : IsCompact K := hfc.image hproj
  have hfun : Continuous (fun p : ℝ × (Fin n → ℝ) => f (i.insertNth p.1 p.2)) := hf.comp hins
  have hsup : ∀ x z, x ∈ (Set.univ : Set ℝ) → z ∉ K → f (i.insertNth x z) = 0 := by
    intro x z hx hz
    by_contra hn
    apply hz
    refine ⟨i.insertNth x z, subset_tsupport f hn, ?_⟩
    funext q
    simp [proj, Fin.insertNth_apply_succAbove]
  constructor
  · have hc := continuousOn_integral_of_compact_support
      (μ := volume.restrict (Set.Ici (v ∘ i.succAbove))) hK hfun.continuousOn hsup
    exact continuousOn_univ.mp hc
  · have hfint : Integrable f := hf.integrable_of_hasCompactSupport hfc
    have hfull : Integrable (fun p : ℝ × (Fin n → ℝ) => f (i.insertNth p.1 p.2))
        (Measure.prod (volume : Measure ℝ) (volume : Measure (Fin n → ℝ))) := by
      have hh := (hem.integrable_comp_emb e.measurableEmbedding).2 hfint
      simpa [Measure.volume_eq_prod, Function.comp_def, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv] using hh
    have hrestr : Integrable (fun p : ℝ × (Fin n → ℝ) => f (i.insertNth p.1 p.2))
        (volume.prod (volume.restrict (Set.Ici (v ∘ i.succAbove)))) := by
      apply hfull.mono_measure
      exact Measure.prod_mono le_rfl Measure.restrict_le_self
    exact hrestr.integral_prod_left

/-- The face derivative holds for every continuous compactly supported test. -/
theorem orthantCumulative_coordinate_deriv {n : ℕ}
    (f : (Fin (n+1) → ℝ) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (v : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    HasDerivAt (fun t : ℝ => orthantCumulative f (fun q => v q + if q = i then t else 0))
      (-(∫ z in Set.Ici (v ∘ i.succAbove), f (i.insertNth (v i) z))) 0 := by
  obtain ⟨hc, hi⟩ := orthant_marginal_regular f hf hfc v i
  exact orthantCumulative_coordinate_deriv_of_marginal f
    (hf.integrable_of_hasCompactSupport hfc) v i hc hi

/-- The face derivative applies to the paper's canonical truncated test. -/
theorem canonical_orthant_coordinate_deriv (M n : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (v : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    HasDerivAt
      (fun t : ℝ => orthantCumulative (lightTruncatedSimplexIntegrand M (n+1) w χ)
        (fun q => v q + if q = i then t else 0))
      (-(∫ z in Set.Ici (v ∘ i.succAbove),
        lightTruncatedSimplexIntegrand M (n+1) w χ (i.insertNth (v i) z))) 0 := by
  have hh := lightTruncatedSimplex_properties M (n+1) w χ ρ r hw hwcompact hχ hcut hvanish
  exact orthantCumulative_coordinate_deriv _ hh.1.continuous hh.2.1 v i

#print axioms orthant_marginal_regular
#print axioms orthantCumulative_coordinate_deriv
#print axioms canonical_orthant_coordinate_deriv
end PrimeShifts
