module
public import Mathlib
@[expose] public section
namespace PrimeShifts
open Filter
open scoped Topology

/-- A common source scale contains both prescribed starts, permits both
lengths, and changes interval length and log scale by at most a factor two. -/
theorem full_half_source_geometry (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∀ᶠ L : ℝ in atTop,
      let X := Real.exp L
      let Y := Real.exp (θ*L)
      let T := 2*X
      let H := T^θ
      T/2 ≤ X ∧ X ≤ T ∧ T/2 ≤ X+Y/2 ∧ X+Y/2 ≤ T ∧
      0 < Y/2 ∧ Y/2 ≤ Y ∧ Y ≤ H ∧ H ≤ 2*Y ∧
      L ≤ Real.log T ∧ Real.log T ≤ 2*L := by
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  let X := Real.exp L
  let Y := Real.exp (θ*L)
  let T := 2*X
  let H := T^θ
  have hX : 0 < X := Real.exp_pos _
  have hY : 0 < Y := Real.exp_pos _
  have hYX : Y ≤ X := Real.exp_le_exp.mpr (by nlinarith)
  have hT : 0 < T := by dsimp [T]; positivity
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2up : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hlogT : Real.log T = Real.log 2 + L := by
    dsimp [T,X]
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Real.exp_ne_zero _), Real.log_exp]
  have hH : H = Real.exp (θ*(Real.log 2+L)) := by
    rw [show H = T^θ by rfl, Real.rpow_def_of_pos hT, hlogT]
    congr 1
    ring
  have hHlo : Y ≤ H := by
    rw [hH]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hHhi : H ≤ 2*Y := by
    calc
      H ≤ Real.exp (Real.log 2 + θ*L) := by
        rw [hH]
        apply Real.exp_le_exp.mpr
        nlinarith
      _ = 2*Y := by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<2)]
  dsimp only [X,Y,T,H] at *
  refine ⟨by linarith,by linarith,by linarith,by linarith,by positivity,by linarith,
    hHlo,hHhi,by linarith,by linarith⟩

#print axioms full_half_source_geometry
end PrimeShifts
