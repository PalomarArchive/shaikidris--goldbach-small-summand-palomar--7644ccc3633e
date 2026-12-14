module
public import EulerGoodInfiniteVariation
@[expose] public section

namespace PrimeShifts
open Finset

/-- The exact source factor differs from one by O(1/q), regardless of
residue collisions. -/
theorem primeSourceFamily_sub_one_bound {ι : Type*} [DecidableEq ι]
    (T : Finset (Finset ι)) (z : ι → ℂ) (q : ℝ) (hq : 2 ≤ q)
    (hz : ∀ U ∈ T, ‖∏ i ∈ U, z i‖ ≤ 1) :
    ‖primeSourceFamily T z q - 1‖ ≤ 2 * T.card / q := by
  let A : ℂ := ∑ U ∈ T, (-1 : ℂ)^U.card * ∏ i ∈ U, z i
  have hA : ‖A‖ ≤ T.card := by
    calc
      _ ≤ ∑ U ∈ T, ‖(-1 : ℂ)^U.card * ∏ i ∈ U, z i‖ := norm_sum_le _ _
      _ ≤ ∑ _U ∈ T, (1 : ℝ) := by
        apply sum_le_sum
        intro U hU
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact hz U hU
      _ = _ := by simp
  have hq0 : 0 < q := by linarith
  have hqm : 0 < q - 1 := by linarith
  have hden : ‖(q : ℂ) - 1‖ = q - 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hqm]
  have hratio : 1 / (q - 1) ≤ 2 / q := by
    apply (div_le_div_iff₀ hqm hq0).2
    linarith
  change ‖(1 + A / ((q : ℂ) - 1)) - 1‖ ≤ _
  rw [add_sub_cancel_left, norm_div, hden]
  calc
    _ ≤ (T.card : ℝ) / (q - 1) := div_le_div_of_nonneg_right hA hqm.le
    _ = (T.card : ℝ) * (1 / (q - 1)) := by ring
    _ ≤ (T.card : ℝ) * (2 / q) := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by ring

/-- For arbitrary source and comparison subset families the quotient is
1+O(1/q), with no assumption that the source factor is nonzero. -/
theorem primeSource_quotient_sub_one_bound (m : ℕ) (T O E : Finset (Finset (Fin m)))
    (z : Fin m → ℂ) (q : ℝ) (hq : 2 ≤ q) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ‖primeSourceFamily T z q / localComparison O E (fun U => ∏ i ∈ U, z i) q - 1‖ ≤
      ((2 * (T.card : ℝ) * Real.exp (2 * E.card) +
        (E.card : ℝ) * 3^E.card + (O.card : ℝ) * 3^O.card) *
        Real.exp (2 * O.card)) / q := by
  let Z := fun U : Finset (Fin m) => ∏ i ∈ U, z i
  let A := primeSourceFamily T z q
  let D := ∏ U ∈ E, (1 - Z U / (q : ℂ))
  let N := ∏ U ∈ O, (1 - Z U / (q : ℂ))
  let KD : ℝ := Real.exp (2 * E.card)
  let KN : ℝ := Real.exp (2 * O.card)
  have hZ (U : Finset (Fin m)) : ‖Z U‖ ≤ 1 := by
    dsimp [Z]
    rw [Complex.norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hz i)
  have hA : ‖A - 1‖ ≤ 2 * (T.card : ℝ) / q :=
    primeSourceFamily_sub_one_bound T z q hq (fun U _ => hZ U)
  have hD : ‖D‖ ≤ KD := by
    have hh := (localProduct_and_inverse_exp E Z q hq (fun U _ => hZ U)).1
    apply hh.trans
    apply Real.exp_le_exp.mpr
    have hq0 : 0 < q := by linarith
    have hratio : 2 / q ≤ 2 := (div_le_iff₀ hq0).2 (by linarith)
    have hh' := mul_le_mul_of_nonneg_left hratio (show 0 ≤ (E.card : ℝ) by positivity)
    convert hh' using 1
    ring
  have hD1 : ‖D - 1‖ ≤ ((E.card : ℝ) * 3^E.card) / q :=
    comparison_product_sub_one_bound E Z q (by linarith) (fun U _ => hZ U)
  have hN1 : ‖N - 1‖ ≤ ((O.card : ℝ) * 3^O.card) / q :=
    comparison_product_sub_one_bound O Z q (by linarith) (fun U _ => hZ U)
  have hNi : ‖N⁻¹‖ ≤ KN := comparison_product_inverse_uniform O Z q hq (fun U _ => hZ U)
  have hNne : N ≠ 0 := localFactor_product_ne_zero O Z q hq (fun U _ => hZ U)
  have hfactor : primeSourceFamily T z q / localComparison O E Z q = A * D * N⁻¹ :=
    primeSource_over_comparison_factorization T O E z q
  have hid : A * D * N⁻¹ - 1 = ((A - 1) * D + (D - 1) - (N - 1)) * N⁻¹ := by
    field_simp
    ring
  rw [hfactor, hid, norm_mul]
  have hnum : ‖(A - 1) * D + (D - 1) - (N - 1)‖ ≤
      (2 * (T.card : ℝ) / q) * KD + ((E.card : ℝ) * 3^E.card) / q +
        ((O.card : ℝ) * 3^O.card) / q := by
    calc
      _ ≤ ‖(A - 1) * D + (D - 1)‖ + ‖N - 1‖ := norm_sub_le _ _
      _ ≤ (‖(A - 1) * D‖ + ‖D - 1‖) + ‖N - 1‖ := by gcongr; exact norm_add_le _ _
      _ = (‖A - 1‖ * ‖D‖ + ‖D - 1‖) + ‖N - 1‖ := by rw [norm_mul]
      _ ≤ _ := by gcongr
  have hKN : 0 ≤ KN := (Real.exp_pos _).le
  calc
    _ ≤ ((2 * (T.card : ℝ) / q) * KD + ((E.card : ℝ) * 3^E.card) / q +
        ((O.card : ℝ) * 3^O.card) / q) * KN :=
      mul_le_mul hnum hNi (norm_nonneg _) (by positivity)
    _ = _ := by dsimp [KD, KN]; ring

noncomputable def exceptionalDeviationCoefficient {m : ℕ}
    (T O E : Finset (Finset (Fin m))) : ℝ :=
  (2 * (T.card : ℝ) * Real.exp (2 * E.card) +
    (E.card : ℝ) * 3^E.card + (O.card : ℝ) * 3^O.card) * Real.exp (2 * O.card)

/-- The exceptional O(1/q) deviation has a single constant depending only
on the number of coordinates. -/
theorem primeSource_quotient_uniform_deviation (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T O E : Finset (Finset (Fin m)))
      (z : Fin m → ℂ) (q : ℝ), 2 ≤ q → (∀ i, ‖z i‖ ≤ 1) →
      ‖primeSourceFamily T z q / localComparison O E (fun U => ∏ i ∈ U, z i) q - 1‖ ≤ C / q := by
  classical
  let Family := Finset (Finset (Fin m))
  let F : Family × Family × Family → ℝ := fun x => exceptionalDeviationCoefficient x.1 x.2.1 x.2.2
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Family × Family × Family)) F
    ⟨(∅, ∅, ∅), Finset.mem_univ _⟩
  let C := max 0 (F x)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro T O E z q hq hz
  have hb : exceptionalDeviationCoefficient T O E ≤ C :=
    (hmax (T, O, E) (Finset.mem_univ _)).trans (le_max_right _ _)
  have hh := primeSource_quotient_sub_one_bound m T O E z q hq hz
  change ‖primeSourceFamily T z q / localComparison O E (fun U => ∏ i ∈ U, z i) q - 1‖ ≤
    exceptionalDeviationCoefficient T O E / q at hh
  exact hh.trans (div_le_div_of_nonneg_right hb (by linarith))

/-- The paper's exact local quotient has a uniform O(1/p) deviation at
all primes, including exceptional and zero-factor primes. -/
theorem paper_local_uniform_deviation (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : Fin m → ℤ) (p : ℕ) (s : Fin m → ℂ),
      2 ≤ (p : ℝ) → (∀ i, 0 ≤ (s i).re) →
      ‖paperSourceFactor m h p s / paperComparisonFactor m h p s - 1‖ ≤ C / p := by
  obtain ⟨C, hC, hc⟩ := primeSource_quotient_uniform_deviation m
  refine ⟨C, hC, ?_⟩
  intro h p s hp hs
  have hp0 : 0 < (p : ℝ) := by linarith
  let z : Fin m → ℂ := fun i => ((p : ℝ) : ℂ)^(-s i)
  let T := residueSubsetFamily h p
  let O := (shiftSubsetFamily h).filter (fun U => ¬Even U.card)
  let E := (shiftSubsetFamily h).filter (fun U => Even U.card)
  have hz : ∀ i, ‖z i‖ ≤ 1 := fun i => primePower_norm_le_one p (s i) (by linarith) (hs i)
  have hb := hc T O E z p hp hz
  have hsource : primeSourceFamily T z p = paperSourceFactor m h p s := by
    rw [primeSourceFamily_as_sumPrimePowers T s p hp0]
    rfl
  have hcomp : localComparison O E (fun U => ∏ i ∈ U, z i) p = paperComparisonFactor m h p s :=
    localComparison_as_paper_product h s p hp0
  rw [hsource, hcomp] at hb
  exact hb

#print axioms primeSource_quotient_uniform_deviation
#print axioms paper_local_uniform_deviation
#print axioms primeSourceFamily_sub_one_bound
#print axioms primeSource_quotient_sub_one_bound
end PrimeShifts
