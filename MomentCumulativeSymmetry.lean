module
public import MomentCanonicalTestDefs
public import MomentFullWeight
public import MomentTestSymmetry
public import Mathlib.MeasureTheory.Integral.Pi
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory

/-- A symmetric integrand has a symmetric cumulative orthant integral.
The equality uses permutation invariance of finite product Lebesgue measure. -/
theorem orthantCumulative_symmetric {j : ℕ} (f : (Fin j → ℝ) → ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin j)) (u : Fin j → ℝ), f (u ∘ σ) = f u)
    (σ : Equiv.Perm (Fin j)) (t : Fin j → ℝ) :
    orthantCumulative f (t ∘ σ) = orthantCumulative f t := by
  classical
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin j => ℝ) σ
  have he (u : Fin j → ℝ) : e u = u ∘ σ.symm := by
    funext i
    simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, Function.comp_def]
  have hc (u : Fin j → ℝ) :
      (∀ i, (t ∘ σ) i ≤ u i) ↔ (∀ i, t i ≤ (e u) i) := by
    rw [he]
    constructor
    · intro hh i
      have hi := hh (σ.symm i)
      simpa [Function.comp_def] using hi
    · intro hh i
      have hi := hh (σ i)
      simpa [Function.comp_def] using hi
  have hf (u : Fin j → ℝ) : f (e u) = f u := by
    rw [he]
    exact hsym σ.symm u
  unfold orthantCumulative
  calc
    (∫ u : Fin j → ℝ, if ∀ i, (t ∘ σ) i ≤ u i then f u else 0) =
        ∫ u : Fin j → ℝ, (fun v => if ∀ i, t i ≤ v i then f v else 0) (e u) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with u
      by_cases hh : ∀ i, (t ∘ σ) i ≤ u i
      · have hh' : ∀ i, t (σ i) ≤ u i := hh
        simp only [Function.comp_apply, if_pos hh', if_pos ((hc u).mp hh), hf u]
      · have hn : ¬ (∀ i, t i ≤ (e u) i) := fun hh' => hh ((hc u).mpr hh')
        have hh' : ¬ (∀ i, t (σ i) ≤ u i) := hh
        simp only [Function.comp_apply, if_neg hh', if_neg hn]
    _ = ∫ u : Fin j → ℝ, if ∀ i, t i ≤ u i then f u else 0 :=
      by
        simpa only [e] using
          (volume_measurePreserving_piCongrLeft (fun _ : Fin j => ℝ) σ).integral_comp'
            (fun v : Fin j → ℝ => if ∀ i, t i ≤ v i then f v else 0)

/-- The concrete log-divisor test inherits cumulative-coordinate symmetry. -/
theorem orthantCumulative_divisor_symmetric {j : ℕ} (f : (Fin j → ℝ) → ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin j)) (u : Fin j → ℝ), f (u ∘ σ) = f u)
    (L : ℝ) (σ : Equiv.Perm (Fin j)) (d : Fin j → ℕ) :
    orthantCumulative f (fun i => Real.log (d (σ i)) / L) =
      orthantCumulative f (fun i => Real.log (d i) / L) := by
  exact orthantCumulative_symmetric f hsym σ (fun i => Real.log (d i) / L)

#print axioms orthantCumulative_symmetric
#print axioms orthantCumulative_divisor_symmetric
end PrimeShifts
