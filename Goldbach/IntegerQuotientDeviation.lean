module
public import Goldbach.IntegerQuotientVariation
public import EulerExceptionalDeviation
public import EulerPaperFrequency
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- Uniform O(1/q) deviation for any integer-source subset family. -/
theorem integerSource_quotient_uniform_deviation (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T O E : Finset (Finset (Fin m))) (z : Fin m → ℂ) (q : ℝ),
      2 ≤ q → (∀ i, ‖z i‖ ≤ 1) →
      ‖integerSourceFamily T z q / localComparison O E (fun U => ∏ i ∈ U, z i) q - 1‖ ≤ C/q := by
  obtain ⟨C,hC,hc⟩ := primeSource_quotient_uniform_deviation m
  refine ⟨2*C, by positivity, ?_⟩
  intro T O E z q hq hz
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hq0)
  have hqC1 : (q:ℂ)-1 ≠ 0 := by
    have hh : q-1 ≠ 0 := ne_of_gt hq1
    exact_mod_cast hh
  let a : ℂ := ((q:ℂ)-1)/(q:ℂ)
  let b : ℂ := 1/(q:ℂ)
  have ha : ‖a‖ ≤ 1 := by
    dsimp [a]
    rw [norm_div, show (q:ℂ)-1 = ((q-1:ℝ):ℂ) by push_cast; ring,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hq1, abs_of_pos hq0]
    exact (div_le_one hq0).mpr (by linarith)
  have hb : ‖b‖ ≤ 1 := by
    dsimp [b]
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
    exact (div_le_one hq0).mpr (by linarith)
  have hsplit (v : Fin m → ℂ) :
      integerSourceFamily T v q / localComparison O E (fun U => ∏ i ∈ U, v i) q =
        a * (primeSourceFamily T v q / localComparison O E (fun U => ∏ i ∈ U, v i) q) +
        b * (1 / localComparison O E (fun U => ∏ i ∈ U, v i) q) := by
    have hsrc : integerSourceFamily T v q = a * primeSourceFamily T v q + b := by
      dsimp [a,b,integerSourceFamily,primeSourceFamily]
      field_simp
      <;> ring
    rw [hsrc]
    ring
  have hab : a+b = 1 := by
    dsimp [a,b]
    field_simp
    <;> ring
  have hp := hc T O E z q hq hz
  have hzero := hc ∅ O E z q hq hz
  simp only [primeSourceFamily, sum_empty, zero_div, add_zero] at hzero
  rw [hsplit z]
  have hdec : a * (primeSourceFamily T z q / localComparison O E (fun U => ∏ i ∈ U, z i) q) +
      b * (1 / localComparison O E (fun U => ∏ i ∈ U, z i) q) - 1 =
      a * (primeSourceFamily T z q / localComparison O E (fun U => ∏ i ∈ U, z i) q - 1) +
      b * (1 / localComparison O E (fun U => ∏ i ∈ U, z i) q - 1) := by
    linear_combination hab
  rw [hdec]
  have hsum := norm_add_le (a * (primeSourceFamily T z q / localComparison O E (fun U => ∏ i ∈ U, z i) q - 1))
      (b * (1 / localComparison O E (fun U => ∏ i ∈ U, z i) q - 1))
  simp only [norm_mul] at hsum
  have hmul1 := mul_le_mul ha hp (norm_nonneg _) (by positivity : 0 ≤ (1:ℝ))
  have hmul2 := mul_le_mul hb hzero (norm_nonneg _) (by positivity : 0 ≤ (1:ℝ))
  have hsum2 := add_le_add hmul1 hmul2
  calc
    _ ≤ _ := hsum
    _ ≤ 1*(C/q) + 1*(C/q) := hsum2
    _ = _ := by ring

/-- Uniform O(1/p) deviation of the actual integer-source quotient,
including exceptional residues and vanishing source factors. -/
theorem integer_local_uniform_deviation (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : Fin m → ℤ) (p : ℕ) (s : Fin m → ℂ),
      2 ≤ (p:ℝ) → (∀ i, 0 ≤ (s i).re) →
      ‖integerSourceFactor m h p s / paperComparisonFactor m h p s - 1‖ ≤ C / p := by
  obtain ⟨C,hC,hc⟩ := integerSource_quotient_uniform_deviation m
  refine ⟨C,hC,?_⟩
  intro h p s hp hs
  have hp0 : 0 < (p:ℝ) := by linarith
  let z : Fin m → ℂ := fun i => ((p:ℝ):ℂ)^(-s i)
  let T := shiftSubsetFamily (fun i => h i % (p:ℤ))
  let O := (shiftSubsetFamily h).filter (fun U => ¬Even U.card)
  let E := (shiftSubsetFamily h).filter (fun U => Even U.card)
  have hz : ∀ i, ‖z i‖ ≤ 1 := fun i => primePower_norm_le_one p (s i) (by linarith) (hs i)
  have hh := hc T O E z p hp hz
  have hterm (U : Finset (Fin m)) :
      (∏ i ∈ U, ((p:ℝ):ℂ)^(-s i)) = ((p:ℝ):ℂ)^(-(∑ i ∈ U, s i)) :=
    primePower_prod U s p hp0
  simp only [Complex.ofReal_natCast] at hterm
  have hsource : integerSourceFamily T z p = integerSourceFactor m h p s := by
    simp only [integerSourceFamily, integerSourceFactor, T, z, Complex.ofReal_natCast, hterm]
  have hcomp : localComparison O E (fun U => ∏ i ∈ U, z i) p = paperComparisonFactor m h p s :=
    localComparison_as_paper_product h s p hp0
  rwa [hsource,hcomp] at hh

#print axioms integer_local_uniform_deviation
#print axioms integerSource_quotient_uniform_deviation
end GoldbachEvenClasses
