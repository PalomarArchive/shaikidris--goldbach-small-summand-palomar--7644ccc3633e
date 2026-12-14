module
public import Goldbach.IntegerPrimorialErrorLimits
public import PrimorialManuscriptCutoff
@[expose] public section
namespace GoldbachEvenClasses
open Filter PrimeShifts
open scoped Topology SchwartzMap ContDiff

theorem smallRadiusCutoff_admissible_fourth :
    ∀ᶠ L : ℝ in atTop, ∀ D : ℤ, 1 ≤ D → (D:ℝ) ≤ L^4 →
      3 ≤ smallRadiusCutoff L ∧ 1 ≤ Real.log (smallRadiusCutoff L) ∧
      smallRadiusCutoff L ≤ ⌈L⌉₊ ∧ Real.log (2*(D:ℝ)) ≤ 16 * smallRadiusCutoff L := by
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
  have hDlog : Real.log (2*(D:ℝ)) ≤ 1+4*Real.log L := by
    have hh := Real.log_le_log (by positivity : (0:ℝ)<2*(D:ℝ)) (show 2*(D:ℝ) ≤ 2*L^4 by nlinarith)
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : L^4 ≠ 0), Real.log_pow] at hh
    have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at hh htwo
    linarith
  have hKreal : (3:ℝ) ≤ smallRadiusCutoff L := by exact_mod_cast hK
  refine ⟨hK,hlogK,hKceil,?_⟩
  nlinarith


#print axioms smallRadiusCutoff_admissible_fourth
end GoldbachEvenClasses
