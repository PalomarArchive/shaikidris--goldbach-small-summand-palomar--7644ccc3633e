module
public import EulerSubsetVariation
@[expose] public section

namespace PrimeShifts

/-- Algebraic cancellation in the good-prime quotient. The difference
between the prime density denominator q-1 and the comparison denominator q
contributes a quadratic term, and no inverse of a source factor is used. -/
theorem quotient_numerator_cancellation
    (N D u v A q : ℂ) (hq : q ≠ 0) (hqm : q - 1 ≠ 0)
    (hlinear : v - u = -A / q) :
    (1 + A / (q - 1)) * D - N =
      (D - 1 - v) - (N - 1 - u) + A / (q - 1) * (D - 1) +
        A / (q * (q - 1)) := by
  field_simp at hlinear ⊢
  linear_combination hlinear * (q - 1)

#print axioms quotient_numerator_cancellation
end PrimeShifts
