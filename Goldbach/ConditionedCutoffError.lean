module
public import Goldbach.ConditionedDivisorAverage
public import Goldbach.DivisorTupleCount
@[expose] public section
namespace GoldbachEvenClasses
open Finset
open PrimeShifts

/-- A product-cutoff family of bounded real divisor weights has the explicit
integer-source replacement error from Appendix C. -/
theorem conditioned_divisor_cutoff_error {m : ℕ} (X Y W b N : ℕ)
    (h : Fin m → ℤ) (T : Finset (Fin m → ℕ)) (F : (Fin m → ℕ) → ℝ) (M : ℝ)
    (hW : 0 < W) (hb : b < W) (hY : 2*W ≤ Y) (hM : 0 ≤ M)
    (hT : ∀ d ∈ T, 0 < correlationModulus d ∧ (correlationModulus d).Coprime W)
    (hpos : ∀ d ∈ T, ∀ i, 1 ≤ d i)
    (hprod : ∀ d ∈ T, (∏ i, d i) ≤ N)
    (hF : ∀ d ∈ T, |F d| ≤ M) :
    let P := (Finset.Ioc X (X+Y)).filter (fun n => n % W = b)
    |(∑ n ∈ P, ∑ d ∈ T.filter (fun d => correlationCompatible h d n), F d) / (P.card:ℝ) -
      ∑ d ∈ T, F d * (integerTupleDensity h d:ℝ)| ≤
      (4*(W:ℝ)/(Y:ℝ)) * (M * ((N:ℝ) * (1+Real.log N)^m)) := by
  classical
  intro P
  have hsum : (∑ d ∈ T, |F d|) ≤ M*(T.card:ℝ) := by
    calc
      _ ≤ ∑ _d ∈ T, M := Finset.sum_le_sum hF
      _ = _ := by simp [mul_comm]
  have hcount := product_cutoff_tuple_card_log m N T hpos hprod
  have hweight : (∑ d ∈ T, |F d|) ≤ M*((N:ℝ)*(1+Real.log N)^m) :=
    hsum.trans (mul_le_mul_of_nonneg_left hcount hM)
  have herr := conditioned_integer_divisor_average_error X Y W b h T F hW hb hY hT
  exact herr.trans (mul_le_mul_of_nonneg_left hweight (by positivity))

#print axioms conditioned_divisor_cutoff_error
end GoldbachEvenClasses
