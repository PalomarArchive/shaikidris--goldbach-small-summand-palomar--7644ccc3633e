module
public import Goldbach.Composite
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter PrimeShifts
open scoped Topology Classical

/-- The paper's positive composite-complement proportion, in real-power
notation and with proper-divisor witnesses. -/
theorem manuscript_real_composite_obstruction (θ C : ℝ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hC : 0 ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ x : ℝ in atTop, ∀ y : ℝ,
      x^θ ≤ y → y ≤ x →
      ∀ P : Finset ℕ,
        (∀ p ∈ P, p ≤ ⌊(Real.log x)^2⌋₊ ∧ p % 2 = 1) → (P.card:ℝ) ≤ C*Real.log x →
        let B := Finset.Ioc ⌊x⌋₊ ⌊x+y⌋₊
        let E := B.filter (fun n => n % 2 = 0)
        ε ≤ (((E.filter (fun n => ∀ p ∈ P, ∃ d : ℕ,
          d ∣ n-p ∧ 2 ≤ d ∧ d < n-p)).card:ℝ)/(E.card:ℝ)) := by
  classical
  obtain ⟨ε,hε,hobs⟩ := real_block_even_fraction θ C hθ hθ1 hC
  refine ⟨ε,hε,?_⟩
  filter_upwards [hobs,real_block_complements_ge_two,eventually_ge_atTop (1:ℝ)] with x hobsX hlarge hx
  intro y hy hyx P hP hcard
  have hxpos : 0 < x := by linarith
  have hy' : Real.exp (θ*Real.log x) ≤ y := by
    simpa only [Real.rpow_def_of_pos hxpos, mul_comm] using hy
  have hypos : 0 ≤ y := le_trans (Real.exp_pos _).le hy'
  let B := Finset.Ioc ⌊x⌋₊ ⌊x+y⌋₊
  let E := B.filter (fun n => n % 2 = 0)
  have heq : E.filter (fun n => ∀ p ∈ P, ¬ (n-p).Prime) =
      E.filter (fun n => ∀ p ∈ P, ∃ d : ℕ, d ∣ n-p ∧ 2 ≤ d ∧ d < n-p) := by
    ext n
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hnE,hnP⟩
      refine ⟨hnE,?_⟩
      intro p hp
      have hnB := (Finset.mem_filter.mp hnE).1
      have hnx : x < (n:ℝ) := (mem_floor_real_block x y (by linarith) (by linarith) n).mp hnB |>.1
      exact (Nat.not_prime_iff_exists_dvd_lt (hlarge n p hnx (hP p hp).1)).mp (hnP p hp)
    · rintro ⟨hnE,hnP⟩
      refine ⟨hnE,?_⟩
      intro p hp
      have hnB := (Finset.mem_filter.mp hnE).1
      have hnx : x < (n:ℝ) := (mem_floor_real_block x y (by linarith) (by linarith) n).mp hnB |>.1
      exact (Nat.not_prime_iff_exists_dvd_lt (hlarge n p hnx (hP p hp).1)).mpr (hnP p hp)
  have hh := hobsX y hy' hyx P hP hcard
  dsimp only at hh ⊢
  rw [← heq]
  exact hh

#print axioms manuscript_real_composite_obstruction
end GoldbachEvenClasses
