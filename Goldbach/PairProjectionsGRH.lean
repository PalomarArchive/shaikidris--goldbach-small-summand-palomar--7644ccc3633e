module
public import Goldbach.PairSmallResiduesGRH

@[expose] public section

/-! # The prime count projections for the logarithmic cutoff -/

namespace Goldbach
open Filter Finset
open scoped Topology

theorem smallGoldbachCountProjections_grh (hg : PrimeShifts.DirichletGRH)
    {θ : ℝ} (hθ : 1/2 < θ) (hθle : θ ≤ 1)
    {h : ℝ → ℕ} (hh : Tendsto h atTop atTop)
    (hcap : ∀ᶠ X : ℝ in atTop, (h X : ℝ) ≤ (Real.log X)^2) :
    SmallGoldbachCountProjections θ h := by
  have hm : BlockPrimeCountMean θ := by
    unfold BlockPrimeCountMean
    apply (PrimeShifts.power_block_normalized_count_of_ordinary
      (PrimeShifts.ordinaryChebyshevSqrtEstimate_grh hg) hθ hθle).congr
    intro X
    ring
  exact smallGoldbachCountProjections_of_blockPrimeCountMean (by linarith) h
    (hh.eventually_ge_atTop 3) hcap (smallPrimeResidueFrequencies_grh hg hh) hm

/-- The two projections follow from the actual prime counts.
The construction of the sieve majorants is a separate premise. -/
theorem logarithmicCutoff_bounds_of_majorants_grh (hg : PrimeShifts.DirichletGRH)
    {θ : ℝ} (hθ : (17 : ℝ) / 30 < θ) (hθle : θ ≤ 1)
    (h : ℝ → ℕ) (t : ℝ → ℝ)
    (hcutoff : ∀ᶠ X : ℝ in atTop, (h X : ℝ) ≤ (Real.log X)^2)
    (hh : Tendsto h atTop atTop)
    (hweights : PrescribedBlockMajorantsBelow θ (logarithmicCutoffCoefficient θ) h)
    (ht : ∀ᶠ X : ℝ in atTop, 0 ≤ t X)
    (htSmall : Tendsto (fun X : ℝ => t X /
      (((oddPrimesUpTo (h X)).card : ℝ) / Real.log X)) atTop (𝓝 0)) :
    logarithmicCutoffCoefficient θ ≤ liminf (fun X : ℝ =>
      let E := evenBlock X (X ^ θ)
      ((E.filter (fun N => t X < (smallGoldbachCount (h X) N : ℝ))).card : ℝ) / (E.card : ℝ))
      atTop ∧
    limsup (fun X : ℝ => goldbachPairMoment X (X ^ θ) (h X)) atTop ≤
      goldbachConst / logarithmicCutoffCoefficient θ :=
  logarithmicCutoff_bounds_of_majorants_and_projections hθ hθle h t hcutoff
    (smallGoldbachCountProjections_grh hg (by linarith) hθle hh hcutoff)
    hweights ht htSmall

end Goldbach
