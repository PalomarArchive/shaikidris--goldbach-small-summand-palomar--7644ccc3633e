module
public import EulerParity
@[expose] public section

namespace PrimeShifts
open Finset

/-- Every factor in the comparison denominator has modulus at least one
half at primes `q ≥ 2`, uniformly for coordinates in the closed unit disk. -/
theorem localFactor_product_lower {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (z : ι → ℂ) (q : ℝ) (hq : 2 ≤ q)
    (hz : ∀ i ∈ S, ‖z i‖ ≤ 1) :
    (1 / 2 : ℝ)^S.card ≤ ‖∏ i ∈ S, (1 - z i / (q : ℂ))‖ := by
  have hq0 : 0 < q := by linarith
  have hf (i : ι) (hi : i ∈ S) : (1 / 2 : ℝ) ≤ ‖1 - z i / (q : ℂ)‖ := by
    have hiq : ‖z i / (q : ℂ)‖ ≤ 1 / q := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
      exact div_le_div_of_nonneg_right (hz i hi) hq0.le
    have hhalf : 1 / q ≤ (1 / 2 : ℝ) := by
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq
    have htriangle := norm_sub_norm_le (1 : ℂ) (z i / (q : ℂ))
    simp only [norm_one] at htriangle
    linarith
  rw [Complex.norm_prod]
  calc
    _ = ∏ _i ∈ S, (1 / 2 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) hf

/-- The comparison product denominator has no zero factors. -/
theorem localFactor_product_ne_zero {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (z : ι → ℂ) (q : ℝ) (hq : 2 ≤ q)
    (hz : ∀ i ∈ S, ‖z i‖ ≤ 1) :
    (∏ i ∈ S, (1 - z i / (q : ℂ))) ≠ 0 := by
  have h := localFactor_product_lower S z q hq hz
  exact norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (by positivity) h))


/-- Fully explicit first-order bound with a denominator constant depending
only on the number of even factors. -/
theorem localComparison_firstOrder_uniform
    {ι : Type*} [DecidableEq ι] (O E : Finset ι) (z : ι → ℂ) (q : ℝ)
    (hq : 2 ≤ q) (hzO : ∀ i ∈ O, ‖z i‖ ≤ 1) (hzE : ∀ i ∈ E, ‖z i‖ ≤ 1) :
    ‖localComparison O E z q - 1 -
      ((∑ i ∈ E, z i / (q : ℂ)) - ∑ i ∈ O, z i / (q : ℂ))‖ ≤
      ((O.card : ℝ)^2 * 2^O.card +
          (E.card : ℝ)^2 * 2^E.card +
          ((O.card : ℝ) + E.card) *
            ((E.card : ℝ) + (E.card : ℝ)^2 * 2^E.card)) *
          (2 : ℝ)^E.card / q^2 := by
  have hq1 : 1 ≤ q := by linarith
  have hD := localFactor_product_ne_zero E z q hq hzE
  have hLower := localFactor_product_lower E z q hq hzE
  have hP : (0 : ℝ) < (1 / 2 : ℝ)^E.card := by positivity
  have hA : 0 ≤ ((O.card : ℝ)^2 * 2^O.card +
      (E.card : ℝ)^2 * 2^E.card +
      ((O.card : ℝ) + E.card) *
        ((E.card : ℝ) + (E.card : ℝ)^2 * 2^E.card)) / q^2 := by positivity
  refine (localComparison_firstOrder O E z q hq1 hzO hzE hD).trans ?_
  calc
    _ ≤ _ / ((1 / 2 : ℝ)^E.card) :=
      div_le_div_of_nonneg_left hA hP hLower
    _ = _ := by
      rw [div_pow]
      simp only [one_pow]
      rw [div_div_eq_mul_div]
      ring

/-- For one repeated-shift group, the comparison factor has the same
linear subset sum as the true prime-source factor. -/
theorem localComparison_group_linear
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (z : ι → ℂ) (q : ℝ)
    (hq : 2 ≤ q)
    (hz : ∀ U ∈ S.powerset.erase ∅, ‖∏ i ∈ U, z i‖ ≤ 1) :
    let T := S.powerset.erase ∅
    let O := T.filter (fun U => ¬Even U.card)
    let E := T.filter (fun U => Even U.card)
    let Z := fun U : Finset ι => ∏ i ∈ U, z i
    ‖localComparison O E Z q - 1 -
      ((∑ U ∈ T, (-1 : ℂ)^U.card * Z U) / (q : ℂ))‖ ≤
      ((O.card : ℝ)^2 * 2^O.card +
          (E.card : ℝ)^2 * 2^E.card +
          ((O.card : ℝ) + E.card) *
            ((E.card : ℝ) + (E.card : ℝ)^2 * 2^E.card)) *
          (2 : ℝ)^E.card / q^2 := by
  classical
  dsimp only
  let T := S.powerset.erase ∅
  let O := T.filter (fun U => ¬Even U.card)
  let E := T.filter (fun U => Even U.card)
  let Z := fun U : Finset ι => ∏ i ∈ U, z i
  have hO : ∀ U ∈ O, ‖Z U‖ ≤ 1 := fun U hU => hz U (mem_filter.mp hU).1
  have hE : ∀ U ∈ E, ‖Z U‖ ≤ 1 := fun U hU => hz U (mem_filter.mp hU).1
  have h := localComparison_firstOrder_uniform O E Z q hq hO hE
  have hsum :
      (∑ U ∈ E, Z U / (q : ℂ)) - ∑ U ∈ O, Z U / (q : ℂ) =
        (∑ U ∈ T, (-1 : ℂ)^U.card * Z U) / (q : ℂ) := by
    rw [nonemptySubsetSigns_parity S z]
    simp only [sum_div, sub_div, T, E, O, Z]
  rw [hsum] at h
  exact h

#print axioms localComparison_firstOrder_uniform
#print axioms localComparison_group_linear
#print axioms localFactor_product_lower
#print axioms localFactor_product_ne_zero
end PrimeShifts
