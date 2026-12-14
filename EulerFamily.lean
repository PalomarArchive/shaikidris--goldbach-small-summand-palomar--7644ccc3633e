module
public import EulerDenominator
@[expose] public section

namespace PrimeShifts
open Finset

/-- Parity decomposition for any allowed subset family, including several
distinct shift groups. -/
theorem signedSubsetFamily_parity {ι : Type*} [DecidableEq ι]
    (T : Finset (Finset ι)) (z : ι → ℂ) :
    (∑ U ∈ T, (-1 : ℂ)^U.card * ∏ i ∈ U, z i) =
      (∑ U ∈ T.filter (fun U => Even U.card), ∏ i ∈ U, z i) -
      (∑ U ∈ T.filter (fun U => ¬Even U.card), ∏ i ∈ U, z i) := by
  classical
  have hsplit := sum_filter_add_sum_filter_not T (fun U => Even U.card)
    (fun U => (-1 : ℂ)^U.card * ∏ i ∈ U, z i)
  have heven :
      (∑ U ∈ T.filter (fun U => Even U.card), (-1 : ℂ)^U.card * ∏ i ∈ U, z i) =
        ∑ U ∈ T.filter (fun U => Even U.card), ∏ i ∈ U, z i := by
    apply sum_congr rfl
    intro U hU
    rw [(mem_filter.mp hU).2.neg_one_pow, one_mul]
  have hodd :
      (∑ U ∈ T.filter (fun U => ¬Even U.card), (-1 : ℂ)^U.card * ∏ i ∈ U, z i) =
        -(∑ U ∈ T.filter (fun U => ¬Even U.card), ∏ i ∈ U, z i) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro U hU
    rw [(Nat.not_even_iff_odd.mp (mem_filter.mp hU).2).neg_one_pow, neg_one_mul]
  rw [← hsplit, heven, hodd, sub_eq_add_neg]

/-- The prime-source factor for a family of nonempty allowed subsets. -/
noncomputable def primeSourceFamily {ι : Type*} [DecidableEq ι]
    (T : Finset (Finset ι)) (z : ι → ℂ) (q : ℝ) : ℂ :=
  1 + (∑ U ∈ T, (-1 : ℂ)^U.card * ∏ i ∈ U, z i) / ((q : ℂ) - 1)

/-- The source factor and comparison product built from the same allowed
subset family differ by an explicit uniform quadratic error. -/
theorem primeSourceFamily_comparison_error
    {ι : Type*} [DecidableEq ι] (T : Finset (Finset ι)) (z : ι → ℂ) (q : ℝ)
    (hq : 2 ≤ q)
    (hz : ∀ U ∈ T, ‖∏ i ∈ U, z i‖ ≤ 1) :
    let O := T.filter (fun U => ¬Even U.card)
    let E := T.filter (fun U => Even U.card)
    let Z := fun U : Finset ι => ∏ i ∈ U, z i
    let C := (O.card : ℝ)^2 * 2^O.card +
      (E.card : ℝ)^2 * 2^E.card +
      ((O.card : ℝ) + E.card) * ((E.card : ℝ) + (E.card : ℝ)^2 * 2^E.card)
    ‖primeSourceFamily T z q - localComparison O E Z q‖ ≤
      (2 * T.card + C * 2^E.card) / q^2 := by
  classical
  dsimp only
  let O := T.filter (fun U => ¬Even U.card)
  let E := T.filter (fun U => Even U.card)
  let Z := fun U : Finset ι => ∏ i ∈ U, z i
  let C : ℝ := (O.card : ℝ)^2 * 2^O.card +
      (E.card : ℝ)^2 * 2^E.card +
      ((O.card : ℝ) + E.card) * ((E.card : ℝ) + (E.card : ℝ)^2 * 2^E.card)
  let A : ℂ := ∑ U ∈ T, (-1 : ℂ)^U.card * Z U
  have hq0 : 0 < q := by linarith
  have hqm : 0 < q - 1 := by linarith
  have hA : ‖A‖ ≤ T.card := by
    calc
      _ ≤ ∑ U ∈ T, ‖(-1 : ℂ)^U.card * Z U‖ := norm_sum_le _ _
      _ ≤ ∑ _U ∈ T, (1 : ℝ) := by
        apply sum_le_sum
        intro U hU
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact hz U hU
      _ = _ := by simp
  have hO : ∀ U ∈ O, ‖Z U‖ ≤ 1 := fun U hU => hz U (mem_filter.mp hU).1
  have hE : ∀ U ∈ E, ‖Z U‖ ≤ 1 := fun U hU => hz U (mem_filter.mp hU).1
  have hcomp := localComparison_firstOrder_uniform O E Z q hq hO hE
  have hsum : (∑ U ∈ E, Z U / (q : ℂ)) - ∑ U ∈ O, Z U / (q : ℂ) =
      A / (q : ℂ) := by
    dsimp [A, Z, E, O]
    rw [signedSubsetFamily_parity T z]
    simp only [sum_div, sub_div]
  rw [hsum] at hcomp
  change ‖localComparison O E Z q - 1 - A / (q : ℂ)‖ ≤ C * 2^E.card / q^2 at hcomp
  have hdiv : ‖A / ((q : ℂ) - 1) - A / (q : ℂ)‖ ≤
      (2 * T.card : ℝ) / q^2 := by
    have hid : A / ((q : ℂ) - 1) - A / (q : ℂ) =
        A / ((q : ℂ) * ((q : ℂ) - 1)) := by
      have h1 : (q : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hq0)
      have h2 : (q : ℂ) - 1 ≠ 0 := by exact_mod_cast (ne_of_gt hqm)
      field_simp
      ring
    rw [hid, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hq0]
    have hden : ‖(q : ℂ) - 1‖ = q - 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hqm]
    rw [hden]
    have hden0 : 0 < q * (q - 1) := mul_pos hq0 hqm
    calc
      _ ≤ (T.card : ℝ) / (q * (q - 1)) :=
        div_le_div_of_nonneg_right hA hden0.le
      _ ≤ (2 * T.card : ℝ) / q^2 := by
        apply (div_le_div_iff₀ hden0 (by positivity)).2
        have hpos : 0 ≤ (T.card : ℝ) * q * (q - 2) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hq0.le) (by linarith)
        nlinarith
  have hid : primeSourceFamily T z q - localComparison O E Z q =
      (A / ((q : ℂ) - 1) - A / (q : ℂ)) -
        (localComparison O E Z q - 1 - A / (q : ℂ)) := by
    dsimp [primeSourceFamily, A, Z]
    ring
  rw [hid]
  exact (norm_sub_le _ _).trans (by
    have hh := add_le_add hdiv hcomp
    convert hh using 1
    ring)

#print axioms primeSourceFamily_comparison_error
end PrimeShifts
#print axioms PrimeShifts.signedSubsetFamily_parity
