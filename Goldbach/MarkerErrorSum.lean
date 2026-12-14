module
public import Goldbach.MarkedErrorSplit
@[expose] public section
namespace GoldbachEvenClasses
open Finset

/-- Uniform per-marker errors with one density factor remain bounded after
summing over all markers when the total marker density is bounded. -/
theorem marker_error_sum_bound {α : Type*} [DecidableEq α]
    (J : Finset α) (e : α → ℝ) (d ε C B : ℝ)
    (hd : 0 ≤ d) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hcount : (J.card:ℝ)*d ≤ B)
    (herr : ∀ a ∈ J, |e a| ≤ d*ε*C) :
    |∑ a ∈ J, e a| ≤ B*ε*C := by
  have hsum := Finset.abs_sum_le_sum_abs (s := J) (f := e)
  have hmajor : (∑ a ∈ J, |e a|) ≤ ∑ _a ∈ J, d*ε*C := Finset.sum_le_sum herr
  have htotal := hsum.trans hmajor
  simp only [Finset.sum_const,nsmul_eq_mul] at htotal
  have hscale := mul_le_mul_of_nonneg_right hcount (mul_nonneg hε hC)
  nlinarith

#print axioms marker_error_sum_bound
end GoldbachEvenClasses
