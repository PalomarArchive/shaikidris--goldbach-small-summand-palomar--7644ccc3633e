module
public import PrimorialErrorLimits
@[expose] public section
namespace PrimeShifts
open Filter
open scoped Topology SchwartzMap ContDiff

/-- The small-radius cutoff in the manuscript. -/
noncomputable def smallRadiusCutoff (L : ℝ) : ℕ := ⌊Real.log L⌋₊

theorem smallRadiusCutoff_tendsto : Tendsto smallRadiusCutoff atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (n:ℝ)] with L hL
  exact Nat.le_floor hL

/-- The cutoff satisfies the primorial estimate's size conditions uniformly
for all radii D ≤ L². -/
theorem smallRadiusCutoff_admissible :
    ∀ᶠ L : ℝ in atTop, ∀ D : ℤ, 1 ≤ D → (D:ℝ) ≤ L^2 →
      3 ≤ smallRadiusCutoff L ∧ 1 ≤ Real.log (smallRadiusCutoff L) ∧
      smallRadiusCutoff L ≤ ⌈L⌉₊ ∧ Real.log (2*(D:ℝ)) ≤ 8 * smallRadiusCutoff L := by
  have hkreal : Tendsto (fun L : ℝ => (smallRadiusCutoff L : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp smallRadiusCutoff_tendsto
  have hklog := Real.tendsto_log_atTop.comp hkreal
  filter_upwards [eventually_ge_atTop (1:ℝ), smallRadiusCutoff_tendsto.eventually_ge_atTop 3,
    hklog.eventually_ge_atTop 1] with L hL hK hlogK
  intro D hD hDle
  have hLpos : 0 < L := by linarith
  have hDpos : 0 < (D:ℝ) := by exact_mod_cast (show (0:ℤ) < D by omega)
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL
  have hfloor : (smallRadiusCutoff L:ℝ) ≤ Real.log L := Nat.floor_le hlog0
  have hfloorlower : Real.log L < (smallRadiusCutoff L:ℝ)+1 := Nat.lt_floor_add_one _
  have hlogL : Real.log L ≤ L := by
    have hh := Real.log_le_sub_one_of_pos hLpos
    linarith
  have hceil : L ≤ (⌈L⌉₊:ℝ) := Nat.le_ceil L
  have hKceil : smallRadiusCutoff L ≤ ⌈L⌉₊ := by exact_mod_cast hfloor.trans (hlogL.trans hceil)
  have hDlog : Real.log (2*(D:ℝ)) ≤ 1+2*Real.log L := by
    have hh := Real.log_le_log (by positivity : (0:ℝ)<2*(D:ℝ)) (show 2*(D:ℝ) ≤ 2*L^2 by nlinarith)
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : L^2 ≠ 0), Real.log_pow] at hh
    have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at hh htwo
    linarith
  have hKreal : (3:ℝ) ≤ smallRadiusCutoff L := by exact_mod_cast hK
  refine ⟨hK,hlogK,hKceil,?_⟩
  nlinarith

/-- The small-radius primorial density sum has uniform vanishing relative
error for the manuscript cutoff, with the prime-progression transfer separate. -/
theorem compact_test_small_radius_density_little_o {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F) :
    ∃ W : 𝓢((Fin m → ℝ), ℂ), ∀ ε : ℝ, 0 < ε →
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin m → ℤ) (D : ℤ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (D : ℝ) ≤ L^2 →
      (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      let K := smallRadiusCutoff L
      let B : ℂ := ((primorial K : ℂ) / (Nat.totient (primorial K) : ℂ)) ^ (shiftValues h).card
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      ‖(∑' d : Fin m → ℕ, if ∀ i, (d i).Coprime (primorial K) then
        ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (primeTupleDensity h d : ℂ)) *
          F (WithLp.toLp 2 (fun i => Real.log (d i) / L)) else 0) -
        (scale*B) * ∫ y, W y * repeatedCoordinateKernel h y‖ ≤ ‖scale*B‖ * ε := by
  classical
  obtain ⟨W,hW⟩ := compact_test_primorial_density_little_o F hcompact hsmooth
    8 (by norm_num) smallRadiusCutoff smallRadiusCutoff_tendsto
  refine ⟨W, ?_⟩
  intro ε hε
  filter_upwards [hW ε hε,smallRadiusCutoff_admissible] with L hWL hadm
  intro h D hD hDexp hDle hshift hbound
  obtain ⟨hK,hlogK,hKL,hscale⟩ := hadm D hD hDle
  exact hWL h D hD hDexp hshift hbound hK hlogK hKL hscale

#print axioms compact_test_small_radius_density_little_o

#print axioms smallRadiusCutoff_tendsto
#print axioms smallRadiusCutoff_admissible
end PrimeShifts
