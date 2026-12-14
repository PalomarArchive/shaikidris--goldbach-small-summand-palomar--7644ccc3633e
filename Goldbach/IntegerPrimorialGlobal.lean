module
public import Goldbach.IntegerPrimorialComplete
public import EulerPrimorialGlobal
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- Uniform complete primorial quotient-product comparison at zero frequency.
All shift dependence is reduced to the radius D; the explicit cutoff bound
is suitable for specialization to the retained Fourier-frequency box. -/
theorem integerPrimorialQuotient_product_explicit_bound (m : ℕ) :
    ∃ A B C L M U C₀ : ℝ,
      0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ L ∧ 0 ≤ M ∧ 0 < U ∧ 0 ≤ C₀ ∧
      ∀ (h : Fin m → ℤ) (s : Fin m → ℂ) (δ : ℝ) (D : ℤ) (K : ℕ) (S : Finset ℕ),
      0 ≤ δ → 1 ≤ D → 2 ≤ K → (∀ p ∈ S, p.Prime ∧ p ≤ K) → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      (∀ i, 0 ≤ (s i).re) → (∀ i, ‖s i‖ ≤ δ) →
      let Tail : ℝ := ((m + 1)^2 : ℕ) * Real.log (2 * (D : ℝ)) / K
      let R : ℝ := Real.log (Real.log K) + C₀ + Tail / Real.log K
      let W : ℝ := Real.log K * (Real.log (Real.log K) + C₀) + Tail
      ‖(∏' p : ℕ, integerPrimorialQuotientFactor m h s S p) -
        (∏' p : ℕ, integerPrimorialQuotientFactor m h (fun _ => 0) S p)‖ ≤
        ((A * δ * (Real.log K * (1 + Real.log K)) + B / K) * Real.exp (2 * C)) *
          Real.exp (7 * (2 : ℝ)^m * R) +
        U * ((L * δ * W) * Real.exp (M * R)) := by
  obtain ⟨A, B, C, L, M, U, hA, hB, hC, hL, hM, hU, hp⟩ :=
    integerPrimorialQuotient_product_frequency_bound m
  obtain ⟨C₀, hC₀, hsums⟩ := paperDiscriminant_primorial_sums m
  refine ⟨A, B, C, L, M, U, C₀, hA, hB, hC, hL, hM, hU, hC₀, ?_⟩
  intro h s δ D K S hδ hD hK hS hshift hDshift hs hnorm
  let P := (paperDiscriminant h).natAbs.primeFactors ∪ S
  let Tail : ℝ := ((m + 1)^2 : ℕ) * Real.log (2 * (D : ℝ)) / K
  let R : ℝ := Real.log (Real.log K) + C₀ + Tail / Real.log K
  let W : ℝ := Real.log K * (Real.log (Real.log K) + C₀) + Tail
  have hRW := hsums h D K S hD hDshift hK hS
  change (∑ p ∈ P, 1 / (p : ℝ)) ≤ R ∧ (∑ p ∈ P, Real.log p / p) ≤ W at hRW
  have hR0 : 0 ≤ ∑ p ∈ P, 1 / (p : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
  have hW0 : 0 ≤ ∑ p ∈ P, Real.log p / p := by
    apply Finset.sum_nonneg
    intro p hpP
    have hpprime : p.Prime := by
      rcases Finset.mem_union.mp hpP with hd | hs
      · exact (Nat.mem_primeFactors.mp hd).1
      · exact (hS p hs).1
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpprime.one_le
    exact div_nonneg (Real.log_nonneg hp1) (by positivity)
  have hWpos : 0 ≤ W := hW0.trans hRW.2
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast (show 1 ≤ K by omega))
  have hgoodTerm : 0 ≤ (A * δ * (Real.log K * (1 + Real.log K)) + B / K) * Real.exp (2 * C) := by
    positivity
  have hh := hp h s δ K S hδ (by omega) hshift hs hnorm (fun p hp => (hS p hp).1)
  change ‖(∏' p : ℕ, integerPrimorialQuotientFactor m h s S p) -
    (∏' p : ℕ, integerPrimorialQuotientFactor m h (fun _ => 0) S p)‖ ≤ _
  apply hh.trans
  have hleft : Real.exp (7 * (2 : ℝ)^m * ∑ p ∈ P, 1 / (p : ℝ)) ≤
      Real.exp (7 * (2 : ℝ)^m * R) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left hRW.1 (by positivity)
  have hright : Real.exp (M * ∑ p ∈ P, 1 / (p : ℝ)) ≤ Real.exp (M * R) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left hRW.1 hM
  have hWbound : L * δ * (∑ p ∈ P, Real.log p / p) ≤ L * δ * W :=
    mul_le_mul_of_nonneg_left hRW.2 (by positivity)
  have hfirst := mul_le_mul_of_nonneg_left hleft hgoodTerm
  have hsecond := mul_le_mul hWbound hright (Real.exp_pos _).le (by positivity : 0 ≤ L * δ * W)
  have hsecond' := mul_le_mul_of_nonneg_left hsecond hU.le
  exact add_le_add hfirst hsecond'


#print axioms integerPrimorialQuotient_product_explicit_bound
end GoldbachEvenClasses
