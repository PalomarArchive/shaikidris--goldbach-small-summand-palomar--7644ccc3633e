module
public import MomentOrthantMixedDerivative
@[expose] public section
namespace PrimeShifts
open MeasureTheory Set Filter Finset
open scoped Topology

/-- Take the negative coordinate derivative in each coordinate, fixing the
already processed coordinates while recursively traversing the tail. -/
noncomputable def allNegativeCoordinates : (n : ℕ) →
    ((Fin n → ℝ) → ℂ) → (Fin n → ℝ) → ℂ
  | 0, F, v => F v
  | n+1, F, v => allNegativeCoordinates n
      (fun z => negativeCoordinateDerivative F 0 (Fin.cons (v 0) z)) (Fin.tail v)

/-- Complete mixed derivative of an orthant cumulative recovers the integrand. -/
theorem allNegativeCoordinates_orthant (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hf : Continuous f) (hfc : HasCompactSupport f) (v : Fin n → ℝ) :
    allNegativeCoordinates n (fun u => (orthantCumulative f u : ℂ)) v = (f v : ℂ) := by
  induction n with
  | zero =>
    have hv : ∀ u : Fin 0 → ℝ, u = v := fun u => Subsingleton.elim u v
    have hu : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      have hh := volume_pi_pi (fun _ : Fin 0 => (Set.univ : Set ℝ))
      simpa using hh
    simp only [allNegativeCoordinates, orthantCumulative]
    have he : (fun u : Fin 0 → ℝ => if ∀ i, v i ≤ u i then f u else 0) = fun _ => f v := by
      funext u
      simp [hv u]
    rw [he, integral_const]
    simp [Measure.real, hu]
  | succ n ih =>
    have hs := orthant_fixed_coordinate_regular f hf hfc (0 : Fin (n+1)) (v 0)
    have he : (fun z : Fin n → ℝ =>
        negativeCoordinateDerivative (fun u => (orthantCumulative f u : ℂ)) 0 (Fin.cons (v 0) z)) =
        (fun z => (orthantCumulative (fun t => f (Fin.cons (v 0) t)) z : ℂ)) := by
      funext z
      have h := complex_orthant_negative_derivative f hf hfc (Fin.cons (v 0) z) 0
      simpa using h
    simp only [allNegativeCoordinates]
    rw [he]
    have hcont : Continuous (fun z => f (Fin.cons (v 0) z)) := by
      simpa only [Fin.insertNth_zero'] using hs.1
    have hcompact : HasCompactSupport (fun z => f (Fin.cons (v 0) z)) := by
      simpa only [Fin.insertNth_zero'] using hs.2
    have h := ih (fun z => f (Fin.cons (v 0) z)) hcont hcompact (Fin.tail v)
    simpa using h

#print axioms allNegativeCoordinates_orthant
end PrimeShifts
