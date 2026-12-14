module
public import Goldbach.PackingGeometry
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter PrimeShifts
open scoped Topology

/-- Uniform positive nonrepresentation on every integer interval with
X^θ ≤ Y ≤ X, for all admissible fixed odd-summand lists. -/
theorem arbitrary_block_original_obstruction (θ C : ℝ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hC : 0 ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ,
      Y ≤ X → Real.exp (θ*Real.log X) ≤ (Y:ℝ) →
      ∀ P : Finset ℕ,
        (∀ p ∈ P, p ≤ ⌊(Real.log X)^2⌋₊ ∧ p % 2 = 1) → (P.card:ℝ) ≤ C*Real.log X →
        ε*(Y:ℝ) ≤ (((Finset.Ioc X (X+Y)).filter
          (fun n => n % 2 = 0 ∧ ∀ p ∈ P, ¬ (n-p).Prime)).card:ℝ) := by
  classical
  obtain ⟨ε,hε,hpack⟩ := packed_natural_start_obstruction
    (θ/32) (θ/16) (θ/4) (θ/8) (θ/256) C
    (by positivity) (by linarith) (by linarith) (by positivity)
    (by linarith) (by linarith) (by positivity) (by linarith) hC (by linarith)
  refine ⟨ε/2,by positivity,?_⟩
  filter_upwards [hpack, manuscript_packing_geometry θ hθ] with X hpackX hgeom
  intro Y hYX hY P hP hcard
  let D := ⌊Real.exp ((θ/2)*Real.log X)⌋₊
  obtain ⟨h2D,hlength⟩ := hgeom Y hYX hY
  have hh := hpackX Y D hlength P hP hcard
  have h2Dreal : (2:ℝ)*(D:ℝ) ≤ Y := by exact_mod_cast h2D
  have hm : (ε/2)*(Y:ℝ) ≤ ε*((Y:ℝ)-(D:ℝ)) := by nlinarith
  exact le_trans hm hh

#print axioms arbitrary_block_original_obstruction
end GoldbachEvenClasses
