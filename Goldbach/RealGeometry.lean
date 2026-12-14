module
public import Mathlib
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter
open scoped Topology

/-- Every sufficiently large real block in the manuscript range contains
an integer block of at least half the length, with a θ/4 power lower bound. -/
theorem real_block_integer_subinterval (θ : ℝ) (hθ : 0 < θ) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ,
      Real.exp (θ*Real.log x) ≤ y → y ≤ x →
      let a := ⌈x⌉₊
      let b := ⌊y⌋₊ - 2
      x ≤ (a:ℝ) ∧ (a:ℝ)+(b:ℝ) ≤ x+y ∧ b ≤ a ∧
      y/2 ≤ (b:ℝ) ∧ Real.exp ((θ/4)*Real.log a) ≤ (b:ℝ) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x) atTop atTop := Real.tendsto_log_atTop
  have hexp : Tendsto (fun x : ℝ => Real.exp ((θ/2)*Real.log x)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos (by positivity : (0:ℝ)<θ/2)).mpr hlog)
  filter_upwards [hexp.eventually_ge_atTop 4, eventually_ge_atTop (2:ℝ)] with x hbig hx
  intro y hy hyx
  let a := ⌈x⌉₊
  let k := ⌊y⌋₊
  let b := k-2
  have hxpos : 0 < x := by linarith
  have hEpos := Real.exp_pos ((θ/2)*Real.log x)
  have hfactor : Real.exp (θ*Real.log x) =
      Real.exp ((θ/2)*Real.log x)*Real.exp ((θ/2)*Real.log x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hybig : 16 ≤ y := by nlinarith
  have hypos : 0 ≤ y := by linarith
  have hklo : (k:ℝ) ≤ y := Nat.floor_le hypos
  have hkhi : y < (k:ℝ)+1 := Nat.lt_floor_add_one y
  have hk2 : 2 ≤ k := by
    have : (2:ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hbcast : (b:ℝ) = (k:ℝ)-2 := by
    dsimp [b]
    rw [Nat.cast_sub hk2]
    norm_num
  have hbhalf : y/2 ≤ (b:ℝ) := by nlinarith
  have haLo : x ≤ (a:ℝ) := Nat.le_ceil x
  have haHi : (a:ℝ) < x+1 := Nat.ceil_lt_add_one hxpos.le
  have hab : (a:ℝ)+(b:ℝ) ≤ x+y := by linarith
  have hba : b ≤ a := by
    have : (b:ℝ) ≤ a := by linarith
    exact_mod_cast this
  have haSquare : (a:ℝ) ≤ x^2 := by nlinarith
  have haPos : (0:ℝ) < a := by linarith
  have hlogUpper : Real.log (a:ℝ) ≤ 2*Real.log x := by
    have hh := Real.log_le_log haPos haSquare
    rw [Real.log_pow] at hh
    simpa using hh
  have hsmall : Real.exp ((θ/4)*Real.log (a:ℝ)) ≤ Real.exp ((θ/2)*Real.log x) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hroom : Real.exp ((θ/2)*Real.log x) ≤ (b:ℝ) := by nlinarith
  exact ⟨haLo,hab,hba,hbhalf,le_trans hsmall hroom⟩

#print axioms real_block_integer_subinterval
end GoldbachEvenClasses
