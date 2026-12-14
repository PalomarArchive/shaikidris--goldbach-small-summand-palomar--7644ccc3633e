module
public import Goldbach.PairMajorantPairMomentLimit
public import Goldbach.PairMajorantFractionLimit
public import Goldbach.PairCountProjections
@[expose] public section

/-!
# The coefficient limit for the logarithmic Goldbach cutoff

The two conclusions use the same cutoff and threshold. The weight may depend
on a coefficient strictly below the target.
-/

namespace Goldbach

open Filter Finset
open scoped Topology

/-- The coefficient in the prescribed-block logarithmic cutoff theorem. -/
noncomputable def logarithmicCutoffCoefficient (θ : ℝ) : ℝ :=
  max (θ / 4) ((7 * θ - 2) / 16)

theorem logarithmicCutoffCoefficient_eq_quarter {θ : ℝ} (hθ : θ ≤ 2 / 3) :
    logarithmicCutoffCoefficient θ = θ / 4 :=
  max_eq_left (by linarith)

theorem logarithmicCutoffCoefficient_eq_improved {θ : ℝ} (hθ : 2 / 3 ≤ θ) :
    logarithmicCutoffCoefficient θ = (7 * θ - 2) / 16 :=
  max_eq_right (by linarith)

/-- For each interior coefficient, one may select a different majorant. Its
mass in each fixed primorial class and its actual second moment are specified
independently of the claimed pair-moment or represented-fraction bounds. -/
def PrescribedBlockMajorantsBelow (θ a : ℝ) (h : ℝ → ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → c < a → ∃ ν : ℝ → ℕ → ℝ,
    PrescribedBlockPrimeMajorant θ c h ν ∧
    PrescribedBlockClassMeans θ (fun X => meanShiftedWeight (ν X) (h X)) ∧
    Tendsto (fun X : ℝ => blockL2Sq X (X ^ θ) (meanShiftedWeight (ν X) (h X)))
      atTop (𝓝 goldbachConst)

/-- The two bounds at the exact logarithmic cutoff coefficient, given
majorants for the interior coefficients and the class means of the count. -/
theorem logarithmicCutoff_bounds_of_majorants_and_projections
    {θ : ℝ} (hθ : (17 : ℝ) / 30 < θ) (_hθle : θ ≤ 1)
    (h : ℝ → ℕ) (t : ℝ → ℝ)
    (hcutoff : ∀ᶠ X : ℝ in atTop, (h X : ℝ) ≤ (Real.log X)^2)
    (hgProj : SmallGoldbachCountProjections θ h)
    (hweights : PrescribedBlockMajorantsBelow θ (logarithmicCutoffCoefficient θ) h)
    (ht : ∀ᶠ X : ℝ in atTop, 0 ≤ t X)
    (htSmall : Tendsto (fun X : ℝ => t X /
      (((oddPrimesUpTo (h X)).card : ℝ) / Real.log X)) atTop (𝓝 0)) :
    logarithmicCutoffCoefficient θ ≤ liminf (fun X : ℝ =>
      let E := evenBlock X (X ^ θ)
      ((E.filter (fun N => t X < (smallGoldbachCount (h X) N : ℝ))).card : ℝ) / (E.card : ℝ))
      atTop ∧
    limsup (fun X : ℝ => goldbachPairMoment X (X ^ θ) (h X)) atTop ≤
      goldbachConst / logarithmicCutoffCoefficient θ := by
  let a := logarithmicCutoffCoefficient θ
  let fraction := fun X : ℝ =>
    let E := evenBlock X (X ^ θ)
    ((E.filter (fun N => t X < (smallGoldbachCount (h X) N : ℝ))).card : ℝ) / (E.card : ℝ)
  let L := liminf fraction atTop
  let B := limsup (fun X : ℝ => goldbachPairMoment X (X ^ θ) (h X)) atTop
  have hθpos : 0 < θ := by linarith
  have ha : 0 < a := lt_of_lt_of_le (by positivity : 0 < θ / 4) (le_max_left _ _)
  have hinner (c : ℝ) (hc : 0 < c) (hca : c < a) :
      c ≤ L ∧ B ≤ goldbachConst / c := by
    obtain ⟨ν, hmajorant, hUClass, hUSecond⟩ := hweights c hc hca
    exact ⟨normalizedSmallGoldbach_liminf_threshold_ge_of_projection hθpos hc h ν t
        hmajorant (fun w hw hF => (hgProj w hw).2 hF) hUClass hUSecond ht htSmall,
      goldbachPairMoment_limsup_le_of_majorant_and_projection hθpos hc h ν
        hmajorant (fun w hw => (hgProj w hw).1) hUClass hUSecond hcutoff⟩
  change a ≤ L ∧ B ≤ goldbachConst / a
  constructor
  · by_contra! hL
    obtain ⟨c, hc, hca⟩ := exists_between (max_lt ha hL)
    have hcb := (hinner c ((le_max_left _ _).trans_lt hc) hca).1
    exact (not_lt_of_ge hcb) ((le_max_right _ _).trans_lt hc)
  · by_contra! hB
    have hBpos : 0 < B := (div_pos goldbachConst_pos ha).trans hB
    have hratio : goldbachConst / B < a :=
      (div_lt_iff₀ hBpos).2 (by simpa only [mul_comm] using (div_lt_iff₀ ha).mp hB)
    obtain ⟨c, hc, hca⟩ := exists_between hratio
    have hcpos := (div_pos goldbachConst_pos hBpos).trans hc
    have hstrict : goldbachConst / c < B :=
      (div_lt_iff₀ hcpos).2 (by simpa only [mul_comm] using (div_lt_iff₀ hBpos).mp hc)
    exact (not_lt_of_ge (hinner c hcpos hca).2) hstrict

theorem logarithmicCutoff_bounds_of_majorants
    {θ : ℝ} (hθ : (17 : ℝ) / 30 < θ) (_hθle : θ ≤ 1)
    (h : ℝ → ℕ) (t : ℝ → ℝ)
    (hcutoff : ∀ᶠ X : ℝ in atTop, (h X : ℝ) ≤ (Real.log X)^2)
    (hgClass : PrescribedBlockClassMeans θ (fun X => normalizedSmallGoldbachCount X (h X)))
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
  logarithmicCutoff_bounds_of_majorants_and_projections hθ _hθle h t hcutoff
    (fun _ hw => ⟨tendsto_mixed_primorialApprox_of_classMeans hgClass hw,
      tendsto_inverse_primorial_mean hgClass hw⟩) hweights ht htSmall

/-- The three-quarter-block constants for the two logarithmic cutoff bounds. -/
theorem logarithmicCutoff_threeQuarter_bounds_of_majorants
    (h : ℝ → ℕ) (t : ℝ → ℝ)
    (hcutoff : ∀ᶠ X : ℝ in atTop, (h X : ℝ) ≤ (Real.log X)^2)
    (hgClass : PrescribedBlockClassMeans (3 / 4) (fun X => normalizedSmallGoldbachCount X (h X)))
    (hweights : PrescribedBlockMajorantsBelow (3 / 4) (13 / 64) h)
    (ht : ∀ᶠ X : ℝ in atTop, 0 ≤ t X)
    (htSmall : Tendsto (fun X : ℝ => t X /
      (((oddPrimesUpTo (h X)).card : ℝ) / Real.log X)) atTop (𝓝 0)) :
    (13 / 64 : ℝ) ≤ liminf (fun X : ℝ =>
      let E := evenBlock X (X ^ (3 / 4 : ℝ))
      ((E.filter (fun N => t X < (smallGoldbachCount (h X) N : ℝ))).card : ℝ) / (E.card : ℝ))
      atTop ∧
    limsup (fun X : ℝ => goldbachPairMoment X (X ^ (3 / 4 : ℝ)) (h X)) atTop ≤
      64 * goldbachConst / 13 := by
  have ha : logarithmicCutoffCoefficient (3 / 4) = 13 / 64 := by
    rw [logarithmicCutoffCoefficient_eq_improved (by norm_num)]
    norm_num
  have hbounds := logarithmicCutoff_bounds_of_majorants (θ := 3 / 4)
    (by norm_num) (by norm_num) h t hcutoff hgClass (by simpa only [ha] using hweights) ht htSmall
  rw [ha, show goldbachConst / (13 / 64 : ℝ) = 64 * goldbachConst / 13 by ring] at hbounds
  exact hbounds

/-- The dyadic-block constants for the two logarithmic cutoff bounds. -/
theorem logarithmicCutoff_dyadic_bounds_of_majorants
    (h : ℝ → ℕ) (t : ℝ → ℝ)
    (hcutoff : ∀ᶠ X : ℝ in atTop, (h X : ℝ) ≤ (Real.log X)^2)
    (hgClass : PrescribedBlockClassMeans 1 (fun X => normalizedSmallGoldbachCount X (h X)))
    (hweights : PrescribedBlockMajorantsBelow 1 (5 / 16) h)
    (ht : ∀ᶠ X : ℝ in atTop, 0 ≤ t X)
    (htSmall : Tendsto (fun X : ℝ => t X /
      (((oddPrimesUpTo (h X)).card : ℝ) / Real.log X)) atTop (𝓝 0)) :
    (5 / 16 : ℝ) ≤ liminf (fun X : ℝ =>
      let E := evenBlock X X
      ((E.filter (fun N => t X < (smallGoldbachCount (h X) N : ℝ))).card : ℝ) / (E.card : ℝ))
      atTop ∧
    limsup (fun X : ℝ => goldbachPairMoment X X (h X)) atTop ≤ 16 * goldbachConst / 5 := by
  have ha : logarithmicCutoffCoefficient 1 = 5 / 16 := by
    rw [logarithmicCutoffCoefficient_eq_improved (by norm_num)]
    norm_num
  have hbounds := logarithmicCutoff_bounds_of_majorants (θ := 1)
    (by norm_num) (by norm_num) h t hcutoff hgClass (by simpa only [ha] using hweights) ht htSmall
  rw [ha, show goldbachConst / (5 / 16 : ℝ) = 16 * goldbachConst / 5 by ring] at hbounds
  simpa only [Real.rpow_one] using hbounds

end Goldbach
