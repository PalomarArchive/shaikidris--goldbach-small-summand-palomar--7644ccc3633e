module
public import EulerFamily
@[expose] public section

namespace PrimeShifts
open Finset

/-- The comparison product is bounded away from zero for all prime values
at least two and monomials in the closed unit disk. -/
theorem localComparison_norm_lower
    {ι : Type*} [DecidableEq ι] (O E : Finset ι) (z : ι → ℂ) (q : ℝ)
    (hq : 2 ≤ q) (hzO : ∀ i ∈ O, ‖z i‖ ≤ 1) (hzE : ∀ i ∈ E, ‖z i‖ ≤ 1) :
    (1 / 2 : ℝ)^(O.card + E.card) ≤ ‖localComparison O E z q‖ := by
  let N : ℂ := ∏ i ∈ O, (1 - z i / (q : ℂ))
  let D : ℂ := ∏ i ∈ E, (1 - z i / (q : ℂ))
  have hN := localFactor_product_lower O z q hq hzO
  have hDpos : 0 < ‖D‖ := norm_pos_iff.mpr (localFactor_product_ne_zero E z q hq hzE)
  have hDupper : ‖D‖ ≤ (2 : ℝ)^E.card := by
    dsimp [D]
    rw [Complex.norm_prod]
    calc
      _ ≤ ∏ _i ∈ E, (2 : ℝ) := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro i hi
        have hq0 : 0 < q := by linarith
        have hratio : ‖z i / (q : ℂ)‖ ≤ 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
          have := div_le_div_of_nonneg_right (hzE i hi) hq0.le
          exact this.trans ((div_le_one hq0).2 (by linarith))
        have ht := norm_sub_le (1 : ℂ) (z i / (q : ℂ))
        simp only [norm_one] at ht
        linarith
      _ = _ := by simp
  change (1 / 2 : ℝ)^(O.card + E.card) ≤ ‖N / D‖
  rw [norm_div]
  have h2 : (0 : ℝ) < 2 ^ E.card := by positivity
  have hNnonneg : 0 ≤ ‖N‖ := norm_nonneg _
  have hfirst : (1 / 2 : ℝ)^O.card / ((2 : ℝ)^E.card) ≤ ‖N‖ / (2 : ℝ)^E.card :=
    div_le_div_of_nonneg_right hN h2.le
  have hsecond : ‖N‖ / ((2 : ℝ)^E.card) ≤ ‖N‖ / ‖D‖ :=
    div_le_div_of_nonneg_left hNnonneg hDpos hDupper
  apply le_trans _ (hfirst.trans hsecond)
  rw [pow_add, div_pow]
  simp [div_eq_mul_inv, inv_pow]

/-- The exact local quotient for an allowed subset family. -/
theorem primeSourceFamily_quotient_error
    {ι : Type*} [DecidableEq ι] (T : Finset (Finset ι)) (z : ι → ℂ) (q : ℝ)
    (hq : 2 ≤ q) (hz : ∀ U ∈ T, ‖∏ i ∈ U, z i‖ ≤ 1) :
    let O := T.filter (fun U => ¬Even U.card)
    let E := T.filter (fun U => Even U.card)
    let Z := fun U : Finset ι => ∏ i ∈ U, z i
    let C := (O.card : ℝ)^2 * 2^O.card +
      (E.card : ℝ)^2 * 2^E.card +
      ((O.card : ℝ) + E.card) * ((E.card : ℝ) + (E.card : ℝ)^2 * 2^E.card)
    ‖primeSourceFamily T z q / localComparison O E Z q - 1‖ ≤
      ((2 * T.card + C * 2^E.card) * 2^(O.card + E.card)) / q^2 := by
  classical
  dsimp only
  let O := T.filter (fun U => ¬Even U.card)
  let E := T.filter (fun U => Even U.card)
  let Z := fun U : Finset ι => ∏ i ∈ U, z i
  let C : ℝ := (O.card : ℝ)^2 * 2^O.card +
      (E.card : ℝ)^2 * 2^E.card +
      ((O.card : ℝ) + E.card) * ((E.card : ℝ) + (E.card : ℝ)^2 * 2^E.card)
  let V := localComparison O E Z q
  have hO : ∀ U ∈ O, ‖Z U‖ ≤ 1 := fun U hU => hz U (mem_filter.mp hU).1
  have hE : ∀ U ∈ E, ‖Z U‖ ≤ 1 := fun U hU => hz U (mem_filter.mp hU).1
  have hlow : (1 / 2 : ℝ)^(O.card + E.card) ≤ ‖V‖ :=
    localComparison_norm_lower O E Z q hq hO hE
  have hlo : 0 < (1 / 2 : ℝ)^(O.card + E.card) := by positivity
  have hV : V ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (hlo.trans_le hlow))
  have herr := primeSourceFamily_comparison_error T z q hq hz
  change ‖primeSourceFamily T z q - V‖ ≤ (2 * T.card + C * 2^E.card) / q^2 at herr
  have hA : 0 ≤ (2 * (T.card : ℝ) + C * 2^E.card) / q^2 := by
    apply (norm_nonneg _).trans herr
  have hnorm : ‖primeSourceFamily T z q / V - 1‖ =
      ‖primeSourceFamily T z q - V‖ / ‖V‖ := by
    rw [show primeSourceFamily T z q / V - 1 =
      (primeSourceFamily T z q - V) / V by field_simp, norm_div]
  change ‖primeSourceFamily T z q / V - 1‖ ≤ _
  rw [hnorm]
  calc
    _ ≤ ((2 * T.card + C * 2^E.card) / q^2) / ‖V‖ :=
      div_le_div_of_nonneg_right herr (norm_nonneg _)
    _ ≤ ((2 * T.card + C * 2^E.card) / q^2) /
        ((1 / 2 : ℝ)^(O.card + E.card)) :=
      div_le_div_of_nonneg_left hA hlo hlow
    _ = _ := by
      rw [div_pow]
      simp only [one_pow]
      rw [div_div_eq_mul_div]
      ring

#print axioms localComparison_norm_lower
#print axioms primeSourceFamily_quotient_error
end PrimeShifts
