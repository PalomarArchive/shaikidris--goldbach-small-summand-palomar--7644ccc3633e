module
public import ProgressionSquarefreeSum
@[expose] public section
namespace PrimeShifts
open Finset

/-- An arbitrary logarithmic saving in the unweighted progression error
survives the weighted Cauchy–Schwarz transfer, with an explicit exponent
budget. This theorem consumes the unweighted distribution estimate. -/
theorem weighted_progression_normalized_saving (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℕ) (Q : Finset ℕ) (E : ℕ → ℝ)
      (Y A z : ℝ) (k R : ℕ), 2 ≤ K → 1 ≤ Real.log K →
      (∀ q ∈ Q, Squarefree q ∧ q ≤ K) → 0 < Y → 1 ≤ z → Real.log K ≤ z →
      0 ≤ A → A ≤ Y*z^R → (∀ q ∈ Q, 0 ≤ E q) → (∀ q ∈ Q, E q ≤ A/q) →
      (∑ q ∈ Q, E q) ≤ Y / z^(2*k+R+⌈((2:ℝ)^m)^2⌉₊) →
      (∑ q ∈ Q, ((2:ℝ)^m)^q.primeFactors.card * E q) / Y ≤ Real.sqrt C / z^k := by
  classical
  obtain ⟨C,hC,hc⟩ := weighted_progression_errors_polylog m
  refine ⟨C,hC,?_⟩
  intro K Q E Y A z k R hK hlog hQ hY hz hlogz hA hAbound hE hpoint hsum
  let P : ℕ := ⌈((2:ℝ)^m)^2⌉₊
  let W : ℝ := ∑ q ∈ Q, ((2:ℝ)^m)^q.primeFactors.card * E q
  let S : ℝ := ∑ q ∈ Q, E q
  have hz0 : 0 < z := by linarith
  have hlog0 : 0 ≤ Real.log K := by linarith
  have hW : 0 ≤ W := by dsimp [W]; apply Finset.sum_nonneg; intro q hq; exact mul_nonneg (by positivity) (hE q hq)
  have hS : 0 ≤ S := Finset.sum_nonneg hE
  have hsquared := hc K Q E A hK hlog hQ hA hE hpoint
  change W^2 ≤ S*(A*C*(Real.log K)^P) at hsquared
  have hlogpow : (Real.log K)^P ≤ z^P := pow_le_pow_left₀ hlog0 hlogz P
  have hpart : A*C*(Real.log K)^P ≤ (Y*z^R)*C*z^P := by gcongr
  have hmul := mul_le_mul hsum hpart (by positivity : 0 ≤ A*C*(Real.log K)^P)
    (by positivity : 0 ≤ Y / z^(2*k+R+P))
  change S ≤ Y / z^(2*k+R+P) at hsum
  have hrhs : (Y / z^(2*k+R+P))*((Y*z^R)*C*z^P) = C*(Y/z^k)^2 := by
    rw [show 2*k+R+P = k+k+R+P by omega, pow_add, pow_add, pow_add]
    field_simp
  rw [hrhs] at hmul
  have hsqrt : (Real.sqrt C)^2 = C := Real.sq_sqrt hC
  have htarget : 0 ≤ Real.sqrt C * (Y/z^k) := by positivity
  have hw2 : W^2 ≤ (Real.sqrt C * (Y/z^k))^2 := by
    nlinarith [hsquared.trans hmul]
  have hw : W ≤ Real.sqrt C * (Y/z^k) := by nlinarith
  apply (div_le_iff₀ hY).2
  convert hw using 1 <;> field_simp <;> ring

/-- The normalized saving specialized to the exact squarefree-modulus
weights used by the divisor-correlation transfer. -/
theorem correlation_progression_error_saving (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℕ) (E : ℕ → ℝ)
      (Y A z : ℝ) (k R : ℕ), 2 ≤ K → 1 ≤ Real.log K →
      0 < Y → 1 ≤ z → Real.log K ≤ z → 0 ≤ A → A ≤ Y*z^R →
      (∀ q ∈ squarefreeCorrelationModuli K, 0 ≤ E q) →
      (∀ q ∈ squarefreeCorrelationModuli K, E q ≤ A/q) →
      (∑ q ∈ squarefreeCorrelationModuli K, E q) ≤ Y / z^(2*k+R+⌈((2:ℝ)^m)^2⌉₊) →
      (∑ q ∈ squarefreeCorrelationModuli K,
        (((2^m)^q.primeFactors.card : ℕ) : ℝ) * E q) / Y ≤ Real.sqrt C / z^k := by
  obtain ⟨C,hC,hbound⟩ := weighted_progression_normalized_saving m
  refine ⟨C,hC,?_⟩
  intro K E Y A z k R hK hlog hY hz hlogz hA hAbound hE hpoint hsum
  have hQ (q : ℕ) (hq : q ∈ squarefreeCorrelationModuli K) : Squarefree q ∧ q ≤ K := by
    obtain ⟨hi,hs⟩ := Finset.mem_filter.mp hq
    exact ⟨hs,(Finset.mem_Icc.mp hi).2⟩
  have hb := hbound K (squarefreeCorrelationModuli K) E Y A z k R hK hlog
    hQ hY hz hlogz hA hAbound hE hpoint hsum
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hb

#print axioms correlation_progression_error_saving

#print axioms weighted_progression_normalized_saving
end PrimeShifts
