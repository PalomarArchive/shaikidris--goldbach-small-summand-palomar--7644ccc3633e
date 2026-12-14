module
public import MomentDeletion
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory Filter
open scoped ContDiff Topology

/-- The deletion expression is square-integrable for the smooth compactly
supported density and bounded continuous cutoff used in the manuscript. -/
theorem scaled_simplex_deletion_integrable (j : ℕ) (g χ : ℝ → ℝ) (K Λ : ℝ)
    (hK : 0 < K) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hχ : Continuous χ) (hχbound : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) :
    Integrable (fun t : Fin j → ℝ =>
      let w := fun u : ℝ => K / Real.sqrt Λ * g (K*u)
      let f : (n : ℕ) → (Fin n → ℝ) → ℝ :=
        fun n v => (-1:ℝ)^n * χ (∑ i, v i) * ∏ i, w (v i)
      (f j t + ∫ u : ℝ, f (j+1) (Fin.snoc t u))^2) := by
  classical
  let w : ℝ → ℝ := fun u => K / Real.sqrt Λ * g (K*u)
  have hw : ContDiff ℝ ∞ w := contDiff_const.mul (hg.comp (contDiff_const.mul contDiff_id))
  have hwc : HasCompactSupport w := by
    have hc : HasCompactSupport (fun u : ℝ => g (K*u)) := by
      simpa only [smul_eq_mul] using hgc.comp_smul (ne_of_gt hK)
    exact hc.mul_left
  have hwi : Integrable w := hw.continuous.integrable_of_hasCompactSupport hwc
  have havg : Continuous (fun x : ℝ => ∫ u, w u * χ (x+u)) := by
    apply continuous_of_dominated (bound := fun u => ‖w u‖)
    · intro x
      exact (hw.continuous.mul (hχ.comp (continuous_const.add continuous_id))).aestronglyMeasurable
    · intro x
      filter_upwards [] with u
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hχbound _).1]
      have hh := (hχbound (x+u)).2
      nlinarith [abs_nonneg (w u)]
    · exact hwi.norm
    · filter_upwards [] with u
      exact continuous_const.mul (hχ.comp (continuous_id.add continuous_const))
  let p : (Fin j → ℝ) → ℝ := fun t => ∏ i, w (t i)
  have hp : Continuous p := by
    have hpd : ContDiff ℝ ∞ p := by
      apply contDiff_prod
      intro i hi
      exact hw.comp (contDiff_apply ℝ (fun _ : Fin j => ℝ) i)
    exact hpd.continuous
  have hpc : HasCompactSupport p := by
    let C : Set (Fin j → ℝ) := Set.univ.pi (fun _ => tsupport w)
    have hC : IsCompact C := isCompact_univ_pi (fun _ => hwc)
    apply HasCompactSupport.intro hC
    intro t ht
    by_contra hn
    apply ht
    intro i hi
    have hwi : w (t i) ≠ 0 := by
      intro hz
      exact hn (Finset.prod_eq_zero (mem_univ i) hz)
    exact subset_tsupport w hwi
  have hs : Continuous (fun t : Fin j → ℝ => ∑ i, t i) := by
    have hsd : ContDiff ℝ ∞ (fun t : Fin j → ℝ => ∑ i, t i) := by
      apply ContDiff.sum
      intro i hi
      exact contDiff_apply ℝ (fun _ : Fin j => ℝ) i
    exact hsd.continuous
  let D : (Fin j → ℝ) → ℝ := fun t => (-1:ℝ)^j * p t *
    (χ (∑ i, t i) - ∫ u, w u * χ ((∑ i, t i)+u))
  have hDc : Continuous D :=
    (continuous_const.mul hp).mul ((hχ.comp hs).sub (havg.comp hs))
  have hDcompact : HasCompactSupport D := hpc.mul_left.mul_right
  have hDsqcompact : HasCompactSupport (fun t => (D t)^2) := by
    have hh : HasCompactSupport (fun t => D t * D t) := hDcompact.mul_right
    simpa only [pow_two] using hh
  have hDi : Integrable (fun t => (D t)^2) :=
    (hDc.pow 2).integrable_of_hasCompactSupport hDsqcompact
  convert hDi using 1
  ext t
  have hid := simplex_deletion_identity j w χ t
  dsimp [D,p,w] at hid ⊢
  rw [hid]

/-- The (A.7) deletion estimate with integrability discharged from the
regularity of the actual constructed test functions. -/
theorem scaled_simplex_deletion_L2_unconditional_integrability (j : ℕ)
    (g χ : ℝ → ℝ) (K Λ B : ℝ) (hK : 0 < K) (hΛ : 0 < Λ) (hB : 0 ≤ B)
    (hg : ∀ u, 0 ≤ g u) (hgs : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hχ : ContDiff ℝ ∞ χ) (hχbound : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hmass : ∫ u, g u = Real.sqrt Λ) (hsquare : ∫ u, (g u)^2 = 1)
    (hlip : ∀ s t, |χ s - χ t| ≤ B * |s-t|) :
    let w := fun u : ℝ => K / Real.sqrt Λ * g (K*u)
    let f : (n : ℕ) → (Fin n → ℝ) → ℝ :=
      fun n v => (-1:ℝ)^n * χ (∑ i, v i) * ∏ i, w (v i)
    (∫ t : Fin j → ℝ, (f j t + ∫ u : ℝ, f (j+1) (Fin.snoc t u))^2) ≤
      ((B / (K*Real.sqrt Λ)) * ∫ u, |u| * g u)^2 * (K/Λ)^j := by
  exact scaled_simplex_deletion_L2 j g χ K Λ B hK hΛ hB hg hgs.continuous hgc
    hχ.continuous hmass hsquare hlip
    (scaled_simplex_deletion_integrable j g χ K Λ hK hgs hgc hχ.continuous hχbound)

#print axioms scaled_simplex_deletion_L2_unconditional_integrability
#print axioms scaled_simplex_deletion_integrable
end PrimeShifts
