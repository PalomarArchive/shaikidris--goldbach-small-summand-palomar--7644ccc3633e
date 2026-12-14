module
public import Goldbach.IntegerGoodPrime
public import EulerPrimorialVariation
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- Integer-source local factor for an arbitrary subset family and coordinate
weights; the denominator is q rather than q−1. -/
noncomputable def integerSourceFamily {ι : Type*} [DecidableEq ι]
    (T : Finset (Finset ι)) (z : ι → ℂ) (q : ℝ) : ℂ :=
  1 + (∑ U ∈ T, (-1:ℂ)^U.card * ∏ i ∈ U, z i) / (q:ℂ)

/-- Integer-source quotients inherit the established uniform local
Lipschitz bound for arbitrary subset families, including zero residues. -/
theorem integerSource_quotient_uniform_variation (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T O E : Finset (Finset (Fin m)))
      (z w : Fin m → ℂ) (q ε : ℝ),
      2 ≤ q → 0 ≤ ε → (∀ i, ‖z i‖ ≤ 1) → (∀ i, ‖w i‖ ≤ 1) →
      (∀ i, ‖z i - w i‖ ≤ ε) →
      ‖integerSourceFamily T z q / localComparison O E (fun U => ∏ i ∈ U, z i) q -
        integerSourceFamily T w q / localComparison O E (fun U => ∏ i ∈ U, w i) q‖ ≤
        C * ε / q := by
  obtain ⟨C,hC,hc⟩ := primeSource_quotient_uniform_variation m
  refine ⟨2*C, by positivity, ?_⟩
  intro T O E z w q ε hq hε hz hw hzw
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
  have hp := hc T O E z w q ε hq hε hz hw hzw
  have hzero := hc ∅ O E z w q ε hq hε hz hw hzw
  simp only [primeSourceFamily, sum_empty, zero_div, add_zero] at hzero
  rw [hsplit z, hsplit w]
  have hdiff : a * (primeSourceFamily T z q / localComparison O E (fun U => ∏ i ∈ U, z i) q) +
      b * (1 / localComparison O E (fun U => ∏ i ∈ U, z i) q) -
      (a * (primeSourceFamily T w q / localComparison O E (fun U => ∏ i ∈ U, w i) q) +
      b * (1 / localComparison O E (fun U => ∏ i ∈ U, w i) q)) =
      a * (primeSourceFamily T z q / localComparison O E (fun U => ∏ i ∈ U, z i) q -
        primeSourceFamily T w q / localComparison O E (fun U => ∏ i ∈ U, w i) q) +
      b * (1 / localComparison O E (fun U => ∏ i ∈ U, z i) q -
        1 / localComparison O E (fun U => ∏ i ∈ U, w i) q) := by ring
  rw [hdiff]
  have hsum := norm_add_le (a * (primeSourceFamily T z q / localComparison O E (fun U => ∏ i ∈ U, z i) q -
        primeSourceFamily T w q / localComparison O E (fun U => ∏ i ∈ U, w i) q))
      (b * (1 / localComparison O E (fun U => ∏ i ∈ U, z i) q -
        1 / localComparison O E (fun U => ∏ i ∈ U, w i) q))
  simp only [norm_mul] at hsum
  have hmul1 := mul_le_mul ha hp (norm_nonneg _) (by positivity : 0 ≤ (1:ℝ))
  have hmul2 := mul_le_mul hb hzero (norm_nonneg _) (by positivity : 0 ≤ (1:ℝ))
  have hsum2 := add_le_add hmul1 hmul2
  calc
    _ ≤ _ := hsum
    _ ≤ 1*(C*ε/q) + 1*(C*ε/q) := hsum2
    _ = _ := by ring

#print axioms integerSource_quotient_uniform_variation
end GoldbachEvenClasses
