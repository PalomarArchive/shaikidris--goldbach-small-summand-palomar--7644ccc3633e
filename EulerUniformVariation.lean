module
public import EulerQuotientVariation
@[expose] public section

namespace PrimeShifts
open Finset

/-- The explicit local quotient Lipschitz coefficient. -/
noncomputable def quotientVariationCoefficient {m : ℕ}
    (T O E : Finset (Finset (Fin m))) : ℝ :=
  let CT := 2 * (T.card : ℝ) * m
  let CD := (E.card : ℝ) * 3^E.card * m
  let CN := (O.card : ℝ) * 3^O.card * (Real.exp (2 * O.card))^2 * m
  let KT := Real.exp (2 * T.card)
  let KD := Real.exp (2 * E.card)
  let KN := Real.exp (2 * O.card)
  (CT * KD + KT * CD) * KN + KT * KD * CN

/-- For fixed coordinate count, one bound works simultaneously for every
choice of source and comparison subset families. -/
theorem quotientVariationCoefficient_uniform (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T O E : Finset (Finset (Fin m))),
      quotientVariationCoefficient T O E ≤ C := by
  classical
  let Family := Finset (Finset (Fin m))
  let F : Family × Family × Family → ℝ := fun x => quotientVariationCoefficient x.1 x.2.1 x.2.2
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Family × Family × Family)) F
    ⟨(∅, ∅, ∅), Finset.mem_univ _⟩
  refine ⟨max 0 (F x), le_max_left _ _, ?_⟩
  intro T O E
  exact (hmax (T, O, E) (Finset.mem_univ _)).trans (le_max_right _ _)

/-- Uniform O(ε/q) local-quotient variation, with one constant for all
shift patterns and all primes. -/
theorem primeSource_quotient_uniform_variation (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T O E : Finset (Finset (Fin m)))
      (z w : Fin m → ℂ) (q ε : ℝ),
      2 ≤ q → 0 ≤ ε → (∀ i, ‖z i‖ ≤ 1) → (∀ i, ‖w i‖ ≤ 1) →
      (∀ i, ‖z i - w i‖ ≤ ε) →
      ‖primeSourceFamily T z q / localComparison O E (fun U => ∏ i ∈ U, z i) q -
        primeSourceFamily T w q / localComparison O E (fun U => ∏ i ∈ U, w i) q‖ ≤
        C * ε / q := by
  obtain ⟨C, hC, hc⟩ := quotientVariationCoefficient_uniform m
  refine ⟨C, hC, ?_⟩
  intro T O E z w q ε hq hε hz hw hzw
  have hh := primeSource_quotient_lipschitz m T O E z w q ε hq hε hz hw hzw
  change ‖primeSourceFamily T z q / localComparison O E (fun U => ∏ i ∈ U, z i) q -
        primeSourceFamily T w q / localComparison O E (fun U => ∏ i ∈ U, w i) q‖ ≤
        quotientVariationCoefficient T O E * ε / q at hh
  exact hh.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hc T O E) hε) (by linarith))

#print axioms quotientVariationCoefficient_uniform
#print axioms primeSource_quotient_uniform_variation
end PrimeShifts
