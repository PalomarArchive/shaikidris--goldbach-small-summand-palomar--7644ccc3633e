module
public import Goldbach.IntegerAbsoluteGlobal
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter PrimeShifts
open scoped Topology

/-- All nonconstant prime terms are absolutely bounded by the local norm sum. -/
theorem integerSourceFactor_sub_one_norm_le {m : ℕ} (h : Fin m → ℤ)
    (p : ℕ) (hp : p.Prime) (s : Fin m → ℂ) :
    ‖integerSourceFactor m h p s - 1‖ ≤ integerLocalAbsoluteSum h p s - 1 := by
  classical
  let U := (Finset.univ : Finset (Fin m)).powerset
  let E := U.erase ∅
  let f := fun B : Finset (Fin m) =>
    (-1 : ℂ)^B.card * ((p:ℝ):ℂ)^(-(∑ i ∈ B, s i)) *
      (integerTupleDensity h (primeDivisorTuple p B) : ℂ)
  have hf : f ∅ = 1 := by simp [f, integerTupleDensity_empty]
  have hsplit := Finset.sum_erase_add (s := U) (f := f) (a := ∅) (by simp [U])
  change (∑ B ∈ E, f B) + f ∅ = (∑ B ∈ U, f B) at hsplit
  have hsplitnorm := Finset.sum_erase_add (s := U) (f := fun B => ‖f B‖) (a := ∅) (by simp [U])
  change (∑ B ∈ E, ‖f B‖) + ‖f ∅‖ = (∑ B ∈ U, ‖f B‖) at hsplitnorm
  have hsource : integerSourceFactor m h p s = ∑ B ∈ U, f B := by
    rw [← integerLocalDensitySum_eq_source h p hp s]
    rfl
  have habs : integerLocalAbsoluteSum h p s = ∑ B ∈ U, ‖f B‖ := rfl
  rw [hsource, habs, ← hsplit, ← hsplitnorm, hf]
  simp only [norm_one]
  simpa using (norm_sum_le E f)

/-- The unconditioned local Euler factors are multiplicable on a right
half-plane, without requiring the offsets to be nonzero or distinct. -/
theorem integerSourceFactor_summable_sub_one {m : ℕ} (h : Fin m → ℤ)
    (s : Fin m → ℂ) (σ : ℝ) (hσ : 0 < σ) (hs : ∀ i, σ ≤ (s i).re) :
    Summable (fun p : ℕ => if p.Prime then integerSourceFactor m h p s - 1 else 0) := by
  classical
  apply Summable.of_norm_bounded (g := fun p : ℕ => (2:ℝ)^(m+1) / (p:ℝ)^(1+σ))
  · have hg : Summable (fun p : ℕ => 1 / (p:ℝ)^(1+σ)) :=
        Real.summable_one_div_nat_rpow.mpr (by linarith)
    convert hg.mul_left ((2:ℝ)^(m+1)) using 1 <;> funext p <;> ring
  · intro p
    by_cases hp : p.Prime
    · simp only [hp, ↓reduceIte]
      have h1 := integerSourceFactor_sub_one_norm_le h p hp s
      have h2 := integerLocalAbsoluteSum_pseries_bound h p hp s σ hσ.le hs
      linarith
    · simp [hp]
      positivity

#print axioms integerSourceFactor_sub_one_norm_le
#print axioms integerSourceFactor_summable_sub_one
end GoldbachEvenClasses
