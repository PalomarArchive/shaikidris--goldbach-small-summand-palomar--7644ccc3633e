module
public import MomentDeletedMarginal
public import MomentMarginalRegularity
public import MomentOrthantAllDerivative
@[expose] public section
namespace PrimeShifts
open MeasureTheory Set Finset
open scoped Topology ContDiff

/-- Integrating the last coordinate over the positive half-line preserves
continuity and compact support in the remaining coordinates. -/
theorem positive_snoc_marginal_continuous_compact {n : ℕ}
    (f : (Fin (n+1) → ℝ) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    Continuous (fun z : Fin n → ℝ => ∫ x in Set.Ici (0:ℝ), f (Fin.snoc z x)) ∧
      HasCompactSupport (fun z : Fin n → ℝ => ∫ x in Set.Ici (0:ℝ), f (Fin.snoc z x)) := by
  classical
  have hins : Continuous (fun p : (Fin n → ℝ) × ℝ => (Fin.snoc p.1 p.2 : Fin (n+1) → ℝ)) := by
    apply continuous_pi
    intro i
    refine Fin.lastCases ?_ (fun q => ?_) i
    · simpa using (continuous_snd : Continuous (fun p : (Fin n → ℝ) × ℝ => p.2))
    · simpa only [Fin.snoc_castSucc, Function.comp_def] using ((continuous_apply q).comp (continuous_fst : Continuous (fun p : (Fin n → ℝ) × ℝ => p.1)))
  have hfun : Continuous (fun p : (Fin n → ℝ) × ℝ => f (Fin.snoc p.1 p.2)) := hf.comp hins
  let Kx : Set ℝ := (fun z : Fin (n+1) → ℝ => z (Fin.last n)) '' tsupport f
  have hKx : IsCompact Kx := hfc.image (continuous_apply (Fin.last n))
  have hsup : ∀ z x, z ∈ (Set.univ : Set (Fin n → ℝ)) → x ∉ Kx → f (Fin.snoc z x) = 0 := by
    intro z x hz hx
    by_contra hn
    apply hx
    exact ⟨Fin.snoc z x,subset_tsupport f hn,by simp⟩
  let Kz : Set (Fin n → ℝ) := (fun u : Fin (n+1) → ℝ => Fin.init u) '' tsupport f
  have hinit : Continuous (fun u : Fin (n+1) → ℝ => Fin.init u) := by
    apply continuous_pi
    intro i
    exact continuous_apply i.castSucc
  have hKz : IsCompact Kz := hfc.image hinit
  constructor
  · have hc := continuousOn_integral_of_compact_support
      (μ := volume.restrict (Set.Ici (0:ℝ))) hKx hfun.continuousOn hsup
    exact continuousOn_univ.mp hc
  · apply HasCompactSupport.intro hKz
    intro z hz
    have hzero : ∀ x : ℝ, f (Fin.snoc z x) = 0 := by
      intro x
      by_contra hn
      apply hz
      refine ⟨Fin.snoc z x,subset_tsupport f hn,?_⟩
      funext i
      simp [Fin.init]
    simp [hzero]

/-- The complete negative derivative of the deleted cumulative is the
original integrand plus its positive last-coordinate marginal. -/
theorem deleted_cumulative_full_derivative {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (g : (Fin (n+1) → ℝ) → ℝ)
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) (v : Fin n → ℝ) :
    allNegativeCoordinates n (fun u =>
      ((orthantCumulative f u + orthantCumulative g (Fin.snoc u 0) : ℝ) : ℂ)) v =
      ((f v + ∫ x in Set.Ici (0:ℝ), g (Fin.snoc v x) : ℝ) : ℂ) := by
  let H : (Fin n → ℝ) → ℝ := fun z => f z + ∫ x in Set.Ici (0:ℝ), g (Fin.snoc z x)
  obtain ⟨hm,hmc⟩ := positive_snoc_marginal_continuous_compact g hg hgc
  have hH : Continuous H := hf.add hm
  have hHc : HasCompactSupport H := hfc.add hmc
  have he : (fun u => ((orthantCumulative f u + orthantCumulative g (Fin.snoc u 0) : ℝ) : ℂ)) =
      (fun u => (orthantCumulative H u : ℂ)) := by
    funext u
    exact_mod_cast deleted_cumulative_eq_cumulative_sum f g
      (hf.integrable_of_hasCompactSupport hfc) (hg.integrable_of_hasCompactSupport hgc) u
  rw [he]
  exact allNegativeCoordinates_orthant n H hH hHc v

/-- The paper's actual deleted test differentiates to f_j + T f_(j+1). -/
theorem truncated_deleted_cumulative_full_derivative (M n : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) (v : Fin n → ℝ) :
    allNegativeCoordinates n (fun u =>
      ((orthantCumulative (lightTruncatedSimplexIntegrand M n w χ) u +
        orthantCumulative (lightTruncatedSimplexIntegrand M (n+1) w χ) (Fin.snoc u 0) : ℝ) : ℂ)) v =
      ((lightTruncatedSimplexIntegrand M n w χ v +
        ∫ x in Set.Ici (0:ℝ), lightTruncatedSimplexIntegrand M (n+1) w χ (Fin.snoc v x) : ℝ) : ℂ) := by
  obtain ⟨hf,hfc,_,_⟩ := lightTruncatedSimplex_properties M n w χ ρ r hw hwcompact hχ hcut hvanish
  obtain ⟨hg,hgc,_,_⟩ := lightTruncatedSimplex_properties M (n+1) w χ ρ r hw hwcompact hχ hcut hvanish
  exact deleted_cumulative_full_derivative _ _ hf.continuous hfc hg.continuous hgc v

#print axioms truncated_deleted_cumulative_full_derivative
#print axioms deleted_cumulative_full_derivative
#print axioms positive_snoc_marginal_continuous_compact
end PrimeShifts
