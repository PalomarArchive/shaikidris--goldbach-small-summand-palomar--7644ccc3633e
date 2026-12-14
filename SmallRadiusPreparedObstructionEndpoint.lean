module
public import SmallRadiusRoundedObstructionEndpoint
public import MomentPreparedData
public import MomentSmoothMarker
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The rounded small-radius obstruction with the smooth test functions,
marker and cancellation dimension constructed rather than assumed. -/
theorem rounded_small_radius_obstruction_prepared_le_one
    (ρ σ σ' σ₁ θ τ C₀ : ℝ)
    (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hσσ : σ < σ')
    (hσσ₁ : σ' < σ₁) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ₁+1/2 < τ) (hθ : θ ≤ 1)
    (hC₀ : 0 < C₀) (H : ℝ → Finset ℤ) (D : ℝ → ℤ)
    (hstruct : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ ∀ a ∈ H L, a ≠ 0 ∧ |a| ≤ D L)
    (hweights : ∀ᶠ L : ℝ in atTop,
      (∑ h ∈ H L, truncatedShiftWeight (smallRadiusCutoff L) h) ≤ C₀*L/4)
    (hMangoldt : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxMangoldtBlockError (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) q) /
          (roundedFullY θ L:ℝ)) * L^T) atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop,
      δ ≤ (((roundedFullPrimes θ L) \ coveredPrimes (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) (H L)).card:ℝ) /
        (roundedFullPrimes θ L).card := by
  let Λ : ℝ := 4*C₀+1
  let β : ℝ := ρ/2
  have hΛ : 0 < Λ := by dsimp [Λ]; linarith
  have hβ : 0 < β := by dsimp [β]; linarith
  have hβρ : β < ρ := by dsimp [β]; linarith
  have hbudget : 4*C₀ ≤ Λ := by dsimp [Λ]; linarith
  obtain ⟨G,hG,hGc,hG0,hGs,_,_⟩ := exists_smooth_prime_marker ρ hρ
  obtain ⟨g,χ,B,M,hgs,hgc,hg,hgv,hmass,hsquare,hgmoment,hχ,hχc,hχbound,hone,hcut,hB,hlip,hM,hcoeff⟩ :=
    exists_prepared_cancellation_data Λ β ρ C₀ G hΛ hβ hβρ
  let w : ℝ → ℝ := fun u => (M:ℝ)/Real.sqrt Λ*g ((M:ℝ)*u)
  have hMpos : (0:ℝ) < M := by exact_mod_cast hM
  have hw : ContDiff ℝ ∞ w := contDiff_const.mul (hgs.comp (contDiff_const.mul contDiff_id))
  have hwc : HasCompactSupport w := by
    have hsc : HasCompactSupport (fun u : ℝ => g ((M:ℝ)*u)) := by
      simpa only [smul_eq_mul] using hgc.comp_smul (ne_of_gt hMpos)
    exact hsc.mul_left
  obtain ⟨r,hr,hzero⟩ := hgv
  have hr' : 0 < r/(M:ℝ) := div_pos hr hMpos
  have hvanish : ∀ x, x < r/(M:ℝ) → w x = 0 := by
    intro x hx
    have hx' : (M:ℝ)*x < r := by
      have hh := (lt_div_iff₀ hMpos).mp hx
      nlinarith
    simp [w,hzero _ hx']
  exact rounded_small_radius_obstruction_of_mangoldt_le_one M w χ G g ρ (r/(M:ℝ)) σ σ' σ₁ θ τ C₀ β Λ B
    hρ hr' hgap hσσ hσσ₁ hτ hτθ hmargin hθ hC₀ hM hβ hΛ hB hbudget hw hwc hχ hcut hvanish
    hG hGc hGs hG0 hg hgs hgc (fun u hu => hzero u (by linarith)) ⟨r,hr,hzero⟩ hmass hsquare
    hgmoment hχbound hone hlip rfl hcoeff.le H D hstruct hweights hMangoldt

#print axioms rounded_small_radius_obstruction_prepared_le_one
end PrimeShifts
