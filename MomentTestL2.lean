module
public import MomentTestFamily
public import Mathlib.MeasureTheory.Integral.Pi
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory
open scoped ContDiff

/-- The upper half of (A.7): on full coordinate space the squared norm
of the product/cutoff test is at most the jth power of the 1D L² mass. -/
theorem simplex_test_L2_upper (j : ℕ) (w χ : ℝ → ℝ) (ρ : ℝ)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hχbound : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) :
    (∫ t : Fin j → ℝ, ((-1:ℝ)^j * χ (∑ i, t i) * ∏ i, w (t i))^2) ≤
      (∫ u : ℝ, (w u)^2)^j := by
  classical
  let f : (Fin j → ℝ) → ℝ := fun t => (-1:ℝ)^j * χ (∑ i, t i) * ∏ i, w (t i)
  have hf := smooth_simplex_test_family j w χ ρ hw hwcompact hχ hcut
  have hfsqcomp : HasCompactSupport (fun t => (f t)^2) := by
    have hh : HasCompactSupport (fun t => f t * f t) := hf.2.1.mul_right
    simpa only [pow_two] using hh
  have hfsqi : Integrable (fun t => (f t)^2) :=
    (hf.1.continuous.pow 2).integrable_of_hasCompactSupport hfsqcomp
  have hwscomp : HasCompactSupport (fun u => (w u)^2) := by
    have hh : HasCompactSupport (fun u => w u * w u) := hwcompact.mul_right
    simpa only [pow_two] using hh
  have hwsi : Integrable (fun u => (w u)^2) :=
    (hw.continuous.pow 2).integrable_of_hasCompactSupport hwscomp
  have hprodi : Integrable (fun t : Fin j → ℝ => ∏ i, (w (t i))^2) :=
    Integrable.fintype_prod (fun _ : Fin j => hwsi)
  have hpt : ∀ t : Fin j → ℝ, (f t)^2 ≤ ∏ i, (w (t i))^2 := by
    intro t
    have hc := hχbound (∑ i, t i)
    have hc2 : (χ (∑ i, t i))^2 ≤ 1 := by nlinarith
    have hp : 0 ≤ ∏ i, (w (t i))^2 := prod_nonneg (fun i hi => sq_nonneg _)
    have hsign : ((-1:ℝ)^j)^2 = 1 := by rw [← pow_mul]; simp
    have heq : (f t)^2 = (χ (∑ i, t i))^2 * ∏ i, (w (t i))^2 := by
      dsimp [f]
      rw [Finset.prod_pow]
      nlinarith
    rw [heq]
    nlinarith
  have hh := integral_mono hfsqi hprodi hpt
  calc
    _ ≤ ∫ t : Fin j → ℝ, ∏ i, (w (t i))^2 := hh
    _ = _ := by
      simpa using (integral_fintype_prod_volume_eq_pow (ι := Fin j) (fun u : ℝ => (w u)^2))

/-- The manuscript's scaled density gives the explicit upper bound M^j. -/
theorem scaled_simplex_test_L2_upper (j : ℕ) (g χ : ℝ → ℝ) (K Λ ρ : ℝ)
    (hK : 0 < K) (hΛ : 0 < Λ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hmass : ∫ u, g u = Real.sqrt Λ) (hsquare : ∫ u, (g u)^2 = 1)
    (hχ : ContDiff ℝ ∞ χ) (hχbound : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) :
    let w := fun u : ℝ => K / Real.sqrt Λ * g (K*u)
    (∫ t : Fin j → ℝ, ((-1:ℝ)^j * χ (∑ i, t i) * ∏ i, w (t i))^2) ≤ (K/Λ)^j := by
  let w : ℝ → ℝ := fun u => K / Real.sqrt Λ * g (K*u)
  have hw : ContDiff ℝ ∞ w := contDiff_const.mul (hg.comp (contDiff_const.mul contDiff_id))
  have hwc : HasCompactSupport w := by
    have hc : HasCompactSupport (fun u : ℝ => g (K*u)) := by
      simpa only [smul_eq_mul] using hgc.comp_smul (ne_of_gt hK)
    exact hc.mul_left
  have hmass := (scaled_cancellation_density g K Λ hK hΛ hmass hsquare).2.1
  have hbound := simplex_test_L2_upper j w χ ρ hw hwc hχ hχbound hcut
  rw [hmass] at hbound
  exact hbound

#print axioms scaled_simplex_test_L2_upper
#print axioms simplex_test_L2_upper
end PrimeShifts
