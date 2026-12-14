module
public import MomentMarkov
@[expose] public section
namespace PrimeShifts
open MeasureTheory Finset
open scoped ContDiff

/-- Markov's lower half of (A.7) for a compactly supported density, provided
its mean and the dimension satisfy the stated first-moment inequality. -/
theorem simplex_test_L2_lower (j : ℕ) (w χ : ℝ → ℝ) (β ρ : ℝ)
    (hβ : 0 < β) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hwpos : ∀ u, u < 0 → w u = 0)
    (hχ : ContDiff ℝ ∞ χ) (hc : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hone : ∀ x, |x| ≤ β → χ x = 1) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hmean : (j:ℝ) * (∫ u, u*(w u)^2) ≤ β/2 * ∫ u, (w u)^2) :
    (∫ u, (w u)^2)^j / 2 ≤
      ∫ t : Fin j → ℝ, ((-1:ℝ)^j * χ (∑ i, t i) * ∏ i, w (t i))^2 := by
  classical
  let P : (Fin j → ℝ) → ℝ := fun t => ∏ i, (w (t i))^2
  let S : (Fin j → ℝ) → ℝ := fun t => ∑ i, t i
  let C : (Fin j → ℝ) → ℝ := fun t => χ (S t)
  let F : (Fin j → ℝ) → ℝ := fun t => (-1:ℝ)^j * χ (S t) * ∏ i, w (t i)
  have hf := smooth_simplex_test_family j w χ ρ hw hwc hχ hcut
  have hfcomp : HasCompactSupport (fun t => (F t)^2) := by
    have hh : HasCompactSupport (fun t => F t * F t) := hf.2.1.mul_right
    simpa only [pow_two] using hh
  have hfi : Integrable (fun t => (F t)^2) :=
    (hf.1.continuous.pow 2).integrable_of_hasCompactSupport hfcomp
  have hw0c : HasCompactSupport (fun u => (w u)^2) := by
    have hh : HasCompactSupport (fun u => w u * w u) := hwc.mul_right
    simpa only [pow_two] using hh
  have hw0i : Integrable (fun u => (w u)^2) :=
    (hw.continuous.pow 2).integrable_of_hasCompactSupport hw0c
  have hw1i : Integrable (fun u => u*(w u)^2) :=
    (continuous_id.mul (hw.continuous.pow 2)).integrable_of_hasCompactSupport hw0c.mul_left
  have hpi : Integrable P := Integrable.fintype_prod (fun _ : Fin j => hw0i)
  have hsi : Integrable (fun t => S t * P t) := squared_density_sum_integrable j w hw0i hw1i
  have heq (t : Fin j → ℝ) : (F t)^2 = (C t)^2*P t := by
    have hsign : ((-1:ℝ)^j)^2 = 1 := by rw [← pow_mul]; simp
    dsimp [F,C,P,S]
    rw [Finset.prod_pow]
    nlinarith
  have hfci : Integrable (fun t => (C t)^2*P t) := by
    convert hfi using 1
    ext t
    exact (heq t).symm
  have hP : ∀ t, 0 ≤ P t := fun t => prod_nonneg (fun i hi => sq_nonneg _)
  have hS : ∀ t, P t ≠ 0 → 0 ≤ S t := by
    intro t ht
    apply sum_nonneg
    intro i hi
    by_contra! hn
    have hz := hwpos (t i) hn
    have hpzero : P t = 0 := prod_eq_zero (mem_univ i) (by simp [hz])
    exact ht hpzero
  have hC : ∀ t, 0 ≤ C t ∧ C t ≤ 1 := fun t => hc (S t)
  have hOne : ∀ t, |S t| ≤ β → C t = 1 := fun t ht => hone (S t) ht
  have hmoment : (∫ t, S t * P t) ≤ β/2 * ∫ t, P t := by
    rw [squared_density_product_sum_moment j w hw0i hw1i, squared_density_product_mass]
    by_cases hj : j = 0
    · subst j; simp; positivity
    · have hjp : 0 < j := Nat.pos_of_ne_zero hj
      have hpow : (∫ u, (w u)^2)^j = (∫ u, (w u)^2)^(j-1) * ∫ u, (w u)^2 := by
        rw [← pow_succ]; congr 1; omega
      rw [hpow]
      have hpowpos : 0 ≤ (∫ u : ℝ, (w u)^2)^(j-1) :=
        pow_nonneg (integral_nonneg (fun u : ℝ => sq_nonneg _)) _
      have hh := mul_le_mul_of_nonneg_right hmean hpowpos
      nlinarith
  have hh := weighted_cutoff_L2_lower volume P S C β hβ hP hS hC hOne hpi hfci hsi hmoment
  rw [squared_density_product_mass] at hh
  convert hh using 1
  apply integral_congr_ae
  filter_upwards [] with t
  exact heq t

/-- The actual scaled test family satisfies the lower half of (A.7) for
all j ≤ K, using the constructed g's first squared moment. -/
theorem scaled_simplex_test_L2_lower (j K : ℕ) (g χ : ℝ → ℝ) (β ρ Λ : ℝ)
    (hK : 0 < K) (hjK : j ≤ K) (hβ : 0 < β) (hΛ : 0 < Λ)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgv : ∃ r : ℝ, 0 < r ∧ ∀ u, u < r → g u = 0)
    (hmass : ∫ u, g u = Real.sqrt Λ) (hsquare : ∫ u, (g u)^2 = 1)
    (hgmoment : (∫ u, u*(g u)^2) < β/2)
    (hχ : ContDiff ℝ ∞ χ) (hc : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hone : ∀ x, |x| ≤ β → χ x = 1) (hcut : ∀ x, ρ ≤ |x| → χ x = 0) :
    let w := fun u : ℝ => (K:ℝ) / Real.sqrt Λ * g ((K:ℝ)*u)
    ((K:ℝ)/Λ)^j / 2 ≤ ∫ t : Fin j → ℝ,
      ((-1:ℝ)^j * χ (∑ i, t i) * ∏ i, w (t i))^2 := by
  let w : ℝ → ℝ := fun u => (K:ℝ) / Real.sqrt Λ * g ((K:ℝ)*u)
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  have hw : ContDiff ℝ ∞ w := contDiff_const.mul (hg.comp (contDiff_const.mul contDiff_id))
  have hwc : HasCompactSupport w := by
    have hc : HasCompactSupport (fun u : ℝ => g ((K:ℝ)*u)) := by
      simpa only [smul_eq_mul] using hgc.comp_smul (ne_of_gt hKr)
    exact hc.mul_left
  have hwpos : ∀ u, u < 0 → w u = 0 := by
    obtain ⟨r,hr,hvanish⟩ := hgv
    intro u hu
    have hz : g ((K:ℝ)*u) = 0 := hvanish _ (by nlinarith)
    simp [w,hz]
  have hm := (scaled_cancellation_density g K Λ hKr hΛ hmass hsquare).2.1
  have hfirst := scaled_density_squared_first_moment g K Λ hKr hΛ
  have hjKr : (j:ℝ) ≤ K := by exact_mod_cast hjK
  have hmean : (j:ℝ) * (∫ u, u*(w u)^2) ≤ β/2 * ∫ u, (w u)^2 := by
    rw [hfirst,hm]
    have hjnonneg : (0:ℝ) ≤ j := by positivity
    have hm1 : (j:ℝ) * (∫ u, u*(g u)^2) ≤ (j:ℝ)*(β/2) :=
      mul_le_mul_of_nonneg_left hgmoment.le hjnonneg
    have hm2 : (j:ℝ)*(β/2) ≤ (K:ℝ)*(β/2) :=
      mul_le_mul_of_nonneg_right hjKr (by positivity)
    calc
      _ = ((j:ℝ) * ∫ u, u*(g u)^2)/Λ := by ring
      _ ≤ ((K:ℝ)*(β/2))/Λ := div_le_div_of_nonneg_right (hm1.trans hm2) hΛ.le
      _ = _ := by ring
  have hh := simplex_test_L2_lower j w χ β ρ hβ hw hwc hwpos hχ hc hone hcut hmean
  rw [hm] at hh
  exact hh

#print axioms scaled_simplex_test_L2_lower
#print axioms simplex_test_L2_lower
end PrimeShifts
