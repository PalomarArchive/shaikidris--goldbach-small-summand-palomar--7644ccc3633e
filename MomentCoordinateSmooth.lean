module
public import MomentPhysicalOperators
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
@[expose] public section
namespace PrimeShifts
open Finset
open scoped ContDiff

/-- Smoothness of a test gives differentiability along every coordinate line. -/
theorem smooth_coordinate_line {m : ℕ} (f : (Fin m → ℝ) → ℂ)
    (hf : ContDiff ℝ ∞ f) (i : Fin m) (v : Fin m → ℝ) :
    DifferentiableAt ℝ (fun t : ℝ => f (fun q => v q + if q = i then t else 0)) 0 := by
  have hp : ContDiff ℝ ∞ (fun t : ℝ => (fun q => v q + if q = i then t else 0)) := by
    apply contDiff_pi.mpr
    intro q
    by_cases hqi : q = i <;> simp [hqi] <;> fun_prop
  exact ((hf.comp hp).differentiable (by simp)).differentiableAt

/-- A negative coordinate derivative of an infinitely smooth test remains
infinitely smooth, expressed through the Fréchet derivative. -/
theorem negativeCoordinateDerivative_smooth {m : ℕ} (f : (Fin m → ℝ) → ℂ)
    (hf : ContDiff ℝ ∞ f) (i : Fin m) :
    ContDiff ℝ ∞ (negativeCoordinateDerivative f i) := by
  classical
  have hident : negativeCoordinateDerivative f i =
      (fun v => -(fderiv ℝ f v) (Pi.single i (1:ℝ))) := by
    funext v
    unfold negativeCoordinateDerivative
    have he : (fun t : ℝ => f (fun q => v q + if q = i then t else 0)) =
        (fun t : ℝ => f (v + t • Pi.single i (1:ℝ))) := by
      funext t
      congr 1
      funext q
      by_cases hq : q = i <;> simp [Pi.single_apply, hq]
    rw [he]
    change -(lineDeriv ℝ f v (Pi.single i (1:ℝ))) = _
    rw [(hf.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv]
  rw [hident]
  exact ((hf.fderiv_right (by simp)).clm_apply contDiff_const).neg

/-- Both derivatives required for a single physical pair operator follow
from smoothness of the starting test. -/
theorem smooth_pair_first_stage {m : ℕ} (f : (Fin m → ℝ) → ℂ)
    (hf : ContDiff ℝ ∞ f) (a b : Fin m) :
    (∀ v : Fin m → ℝ, DifferentiableAt ℝ
      (fun t : ℝ => f (fun q => v q + if q = a then t else 0)) 0) ∧
    (∀ v : Fin m → ℝ, DifferentiableAt ℝ
      (fun t : ℝ => negativeCoordinateDerivative f a (fun q => v q + if q = b then t else 0)) 0) :=
  ⟨smooth_coordinate_line f hf a,
    smooth_coordinate_line (negativeCoordinateDerivative f a) (negativeCoordinateDerivative_smooth f hf a) b⟩

#print axioms smooth_coordinate_line
#print axioms negativeCoordinateDerivative_smooth
#print axioms smooth_pair_first_stage
end PrimeShifts
