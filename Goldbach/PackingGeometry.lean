module
public import Goldbach.PackedObstruction
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter PrimeShifts
open scoped Topology

/-- At exponent θ/4, local blocks throughout an interval of length at most
X fit under a common cap D with 2D ≤ Y whenever Y ≥ X^θ. -/
theorem manuscript_packing_geometry (θ : ℝ) (hθ : 0 < θ) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ,
      Y ≤ X → Real.exp (θ*Real.log X) ≤ (Y:ℝ) →
      let D := ⌊Real.exp ((θ/2)*Real.log X)⌋₊
      2*D ≤ Y ∧ ∀ a, X ≤ a → a ≤ X+Y →
        0 < roundedFullY (θ/4) (Real.log a) ∧
          roundedFullY (θ/4) (Real.log a) ≤ D := by
  have hh : (0:ℝ) < θ/2 := by positivity
  have hlog : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun X : ℕ => Real.exp ((θ/2)*Real.log (X:ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hh).mpr hlog)
  filter_upwards [hexp.eventually_ge_atTop 2, eventually_ge_atTop (2:ℕ)] with X hbig hX
  intro Y hYX hY
  let L := Real.log (X:ℝ)
  let D := ⌊Real.exp ((θ/2)*L)⌋₊
  have hXreal : (0:ℝ) < X := by exact_mod_cast (show 0<X by omega)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1≤X by omega))
  have hD : (D:ℝ) ≤ Real.exp ((θ/2)*L) := Nat.floor_le (Real.exp_pos _).le
  have hfactor : Real.exp (θ*L) = Real.exp ((θ/2)*L)*Real.exp ((θ/2)*L) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2D : (2*D:ℝ) ≤ Y := by
    push_cast
    have h := Real.exp_pos ((θ/2)*L)
    nlinarith
  refine ⟨by exact_mod_cast h2D,?_⟩
  intro a ha haY
  have ha2 : a ≤ X^2 := by nlinarith
  have hareal : (a:ℝ) ≤ (X:ℝ)^2 := by exact_mod_cast ha2
  have hlogupper : Real.log (a:ℝ) ≤ 2*L := by
    have hs := Real.log_le_log (by exact_mod_cast (show 0<a by omega)) hareal
    rw [Real.log_pow] at hs
    simpa [L] using hs
  have hlognonneg : 0 ≤ Real.log (a:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤a by omega))
  have harg : (θ/4)*Real.log (a:ℝ) ≤ (θ/2)*L := by nlinarith
  have hupper : roundedFullY (θ/4) (Real.log a) ≤ D := by
    apply Nat.floor_mono
    exact Real.exp_le_exp.mpr harg
  have hone : 1 ≤ Real.exp ((θ/4)*Real.log (a:ℝ)) := by
    simpa using Real.exp_le_exp.mpr (show (0:ℝ) ≤ (θ/4)*Real.log (a:ℝ) by positivity)
  have hpos : 0 < roundedFullY (θ/4) (Real.log a) := by
    have hone' : ((1:ℕ):ℝ) ≤ Real.exp ((θ/4)*Real.log (a:ℝ)) := by
      simpa only [Nat.cast_one] using hone
    have : 1 ≤ roundedFullY (θ/4) (Real.log a) := Nat.le_floor hone'
    omega
  exact ⟨hpos,hupper⟩

#print axioms manuscript_packing_geometry
end GoldbachEvenClasses
