module
public import DensityOneLowerAssembly
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- A positive gap between normalized second and hit-weighted moments,
together with a fourth-moment bound, forces a positive zero-hit fraction. -/
theorem integer_zero_hit_fraction_of_moments {ι : Type*} [DecidableEq ι]
    (P : Finset ι) (z : ι → ℝ) (hits : ι → ℕ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 < b)
    (hmass : a ≤ (∑ i ∈ P, (z i)^2)/(P.card:ℝ) -
      (∑ i ∈ P, (hits i:ℝ)*(z i)^2)/(P.card:ℝ))
    (hfourth : (∑ i ∈ P, (z i)^4)/(P.card:ℝ) ≤ b) :
    a^2 / b ≤ ((P.filter (fun i => hits i = 0)).card:ℝ)/(P.card:ℝ) := by
  classical
  let w : ι → ℝ := fun _ => ((P.card:ℝ)⁻¹)
  have hw : ∀ i ∈ P, 0 ≤ w i := by intro i hi; dsimp [w]; positivity
  have hsecond : (∑ i ∈ P, w i * (z i)^2) = (∑ i ∈ P, (z i)^2)/(P.card:ℝ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [w]
    ring
  have hhit : (∑ i ∈ P, w i * (hits i:ℝ) * (z i)^2) =
      (∑ i ∈ P, (hits i:ℝ) * (z i)^2)/(P.card:ℝ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [w]
    ring
  have hfour : (∑ i ∈ P, w i * (z i)^4) = (∑ i ∈ P, (z i)^4)/(P.card:ℝ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [w]
    ring
  have hm : a ≤ (∑ i ∈ P, w i * (z i)^2) -
      ∑ i ∈ P, w i * (hits i:ℝ) * (z i)^2 := by
    rw [hsecond,hhit]
    exact hmass
  have hf : (∑ i ∈ P, w i * (z i)^4) ≤ b := by
    rw [hfour]
    exact hfourth
  have h := weighted_zero_hits_of_moments P w z hits a b hw ha hb hm hf
  simpa only [w, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv] using h

#print axioms integer_zero_hit_fraction_of_moments
end GoldbachEvenClasses
