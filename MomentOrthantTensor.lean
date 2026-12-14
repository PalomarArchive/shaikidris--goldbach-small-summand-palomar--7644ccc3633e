module
public import MomentOrthantAllDerivative
public import MomentTruncatedPaired
public import Mathlib.MeasureTheory.Integral.Prod
@[expose] public section
namespace PrimeShifts
open MeasureTheory Set Finset
open scoped Topology ContDiff

/-- Tensor product of tests on adjacent finite coordinate blocks. -/
noncomputable def orthantTensor {j k : ℕ}
    (f : (Fin j → ℝ) → ℝ) (g : (Fin k → ℝ) → ℝ) : (Fin (j+k) → ℝ) → ℝ :=
  fun u => f (fun q => u (Fin.castAdd k q)) * g (fun q => u (Fin.natAdd j q))

/-- A product of compactly supported continuous tests remains continuous and
compactly supported after joining their coordinate blocks. -/
theorem orthantTensor_regular {j k : ℕ}
    (f : (Fin j → ℝ) → ℝ) (g : (Fin k → ℝ) → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    Continuous (orthantTensor f g) ∧ HasCompactSupport (orthantTensor f g) := by
  classical
  let left : (Fin (j+k) → ℝ) → (Fin j → ℝ) := fun t i => t (Fin.castAdd k i)
  let right : (Fin (j+k) → ℝ) → (Fin k → ℝ) := fun t i => t (Fin.natAdd j i)
  have hl : Continuous left := by
    apply continuous_pi
    intro i
    exact continuous_apply (Fin.castAdd k i)
  have hr : Continuous right := by
    apply continuous_pi
    intro i
    exact continuous_apply (Fin.natAdd j i)
  constructor
  · exact (hf.comp hl).mul (hg.comp hr)
  · let C : Set (Fin (j+k) → ℝ) :=
      (tsupport f ×ˢ tsupport g).image (fun q => Fin.append q.1 q.2)
    have hC : IsCompact C := (hfc.prod hgc).image (Fin.continuous_append j k)
    apply HasCompactSupport.intro hC
    intro t ht
    by_contra hn
    have hn' : f (left t) ≠ 0 ∧ g (right t) ≠ 0 := mul_ne_zero_iff.mp hn
    apply ht
    refine ⟨(left t, right t), ⟨subset_tsupport f hn'.1, subset_tsupport g hn'.2⟩, ?_⟩
    exact Fin.append_castAdd_natAdd

/-- Full mixed differentiation of the tensor cumulative returns the product
of the two coupled test integrands. -/
theorem orthantTensor_all_derivatives {j k : ℕ}
    (f : (Fin j → ℝ) → ℝ) (g : (Fin k → ℝ) → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (v : Fin (j+k) → ℝ) :
    allNegativeCoordinates (j+k) (fun u => (orthantCumulative (orthantTensor f g) u : ℂ)) v =
      (f (fun q => v (Fin.castAdd k q)) : ℂ) * (g (fun q => v (Fin.natAdd j q)) : ℂ) := by
  have h := orthantTensor_regular f g hf hg hfc hgc
  rw [allNegativeCoordinates_orthant _ _ h.1 h.2]
  simp [orthantTensor]

/-- The cumulative of a block tensor is the product of its two cumulative
integrals. -/
theorem orthantCumulative_tensor {j k : ℕ}
    (f : (Fin j → ℝ) → ℝ) (g : (Fin k → ℝ) → ℝ) (v : Fin (j+k) → ℝ) :
    orthantCumulative (orthantTensor f g) v =
      orthantCumulative f (fun q => v (Fin.castAdd k q)) *
      orthantCumulative g (fun q => v (Fin.natAdd j q)) := by
  classical
  let e : ((Fin j → ℝ) × (Fin k → ℝ)) ≃ᵐ (Fin (j+k) → ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin j ⊕ Fin k => ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (j+k) => ℝ) (finSumFinEquiv : Fin j ⊕ Fin k ≃ Fin (j+k)))
  have hem : MeasurePreserving e := by
    exact (volume_measurePreserving_piCongrLeft (fun _ : Fin (j+k) => ℝ) (finSumFinEquiv : Fin j ⊕ Fin k ≃ Fin (j+k))).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin j ⊕ Fin k => ℝ))
  have he (p : (Fin j → ℝ) × (Fin k → ℝ)) : e p = Fin.append p.1 p.2 := by
    funext q
    refine Fin.addCases (fun i => ?_) (fun i => ?_) q
    · simp only [Fin.append_left]
      change (MeasurableEquiv.piCongrLeft (fun _ : Fin (j+k) => ℝ)
        (finSumFinEquiv : Fin j ⊕ Fin k ≃ Fin (j+k))
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin j ⊕ Fin k => ℝ)).symm p))
        (finSumFinEquiv (Sum.inl i)) = p.1 i
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      rfl
    · simp only [Fin.append_right]
      change (MeasurableEquiv.piCongrLeft (fun _ : Fin (j+k) => ℝ)
        (finSumFinEquiv : Fin j ⊕ Fin k ≃ Fin (j+k))
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin j ⊕ Fin k => ℝ)).symm p))
        (finSumFinEquiv (Sum.inr i)) = p.2 i
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      rfl
  unfold orthantCumulative
  rw [← hem.integral_comp e.measurableEmbedding, Measure.volume_eq_prod]
  calc
    _ = ∫ p : (Fin j → ℝ) × (Fin k → ℝ),
        (if ∀ q, v (Fin.castAdd k q) ≤ p.1 q then f p.1 else 0) *
        (if ∀ q, v (Fin.natAdd j q) ≤ p.2 q then g p.2 else 0)
          ∂((volume : Measure (Fin j → ℝ)).prod (volume : Measure (Fin k → ℝ))) := by
      apply integral_congr_ae
      filter_upwards with p
      rw [he]
      simp only [orthantTensor, Fin.append_left, Fin.append_right, Fin.forall_fin_add]
      split_ifs <;> simp_all
    _ = _ := by
      simpa only using (integral_prod_mul
        (μ := (volume : Measure (Fin j → ℝ))) (ν := (volume : Measure (Fin k → ℝ)))
        (fun u => if ∀ q, v (Fin.castAdd k q) ≤ u q then f u else 0)
        (fun u => if ∀ q, v (Fin.natAdd j q) ≤ u q then g u else 0))

/-- The complete mixed derivative of the paired cumulative test is the
product of the original integrands, with no coordinate-separation assumption
inside either test. -/
theorem paired_cumulative_all_derivatives {j k : ℕ}
    (f : (Fin j → ℝ) → ℝ) (g : (Fin k → ℝ) → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (v : Fin (j+k) → ℝ) :
    allNegativeCoordinates (j+k) (fun u =>
      ((orthantCumulative f (fun q => u (Fin.castAdd k q)) *
        orthantCumulative g (fun q => u (Fin.natAdd j q)) : ℝ) : ℂ)) v =
      (f (fun q => v (Fin.castAdd k q)) : ℂ) * (g (fun q => v (Fin.natAdd j q)) : ℂ) := by
  have he : (fun u : Fin (j+k) → ℝ =>
      ((orthantCumulative f (fun q => u (Fin.castAdd k q)) *
        orthantCumulative g (fun q => u (Fin.natAdd j q)) : ℝ) : ℂ)) =
      (fun u => (orthantCumulative (orthantTensor f g) u : ℂ)) := by
    funext u
    rw [orthantCumulative_tensor]
  rw [he]
  exact orthantTensor_all_derivatives f g hf hg hfc hgc v

/-- Applied to the manuscript test, the complete mixed derivative of the
paired cumulative is the product of the two canonical integrands. -/
theorem canonical_paired_all_derivatives (M j : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) (v : Fin (j+j) → ℝ) :
    allNegativeCoordinates (j+j) (fun u =>
      ((orthantCumulative (lightTruncatedSimplexIntegrand M j w χ) (fun q => u (Fin.castAdd j q)) *
        orthantCumulative (lightTruncatedSimplexIntegrand M j w χ) (fun q => u (Fin.natAdd j q)) : ℝ) : ℂ)) v =
      (lightTruncatedSimplexIntegrand M j w χ (fun q => v (Fin.castAdd j q)) : ℂ) *
      (lightTruncatedSimplexIntegrand M j w χ (fun q => v (Fin.natAdd j q)) : ℂ) := by
  have hf := lightTruncatedSimplex_properties M j w χ ρ r hw hwcompact hχ hcut hvanish
  exact paired_cumulative_all_derivatives _ _ hf.1.continuous hf.1.continuous hf.2.1 hf.2.1 v

#print axioms canonical_paired_all_derivatives
#print axioms orthantCumulative_tensor
#print axioms paired_cumulative_all_derivatives
#print axioms orthantTensor_all_derivatives
end PrimeShifts
