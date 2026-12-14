module
public import Goldbach.IntegerPrimorialSplit
public import Goldbach.IntegerExceptional
public import EulerPrimorialComplete
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- Masked good-prime products remain uniformly bounded. -/
theorem integerMaskedGood_tprod_norm_uniform (m : ℕ) :
    ∃ U : ℝ, 0 < U ∧ ∀ (h : Fin m → ℤ) (s : Fin m → ℂ) (S : Finset ℕ),
      (∀ i, h i ≠ 0) → (∀ i, 0 ≤ (s i).re) →
      ‖∏' p : ℕ, integerMaskedGoodFactor m h s S p‖ ≤ U := by
  classical
  obtain ⟨C, hC, hdev⟩ := integerGoodPrime_deviation_uniform m
  refine ⟨1 + C*Real.exp C, by positivity, ?_⟩
  intro h s S hshift hs
  let f := integerMaskedGoodFactor m h s S
  let F := integerGoodPrimeFactor m h s
  have hF : Summable (fun p => ‖F p - 1‖) := integerGoodPrimeFactor_summable_deviation m h s hshift hs
  have hle (p : ℕ) : ‖f p - 1‖ ≤ ‖F p - 1‖ := by
    by_cases hp : p ∈ S <;> simp [f, F, integerMaskedGoodFactor, hp]
  have hf : Summable (fun p => ‖f p - 1‖) := hF.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have hprod : Multipliable f := by
    have hh := multipliable_one_add_of_summable hf
    convert hh using 1
    funext p
    ring
  have hsum : (∑' p, ‖f p - 1‖) ≤ C :=
    (Summable.tsum_le_tsum hle hf hF).trans (hdev h s hshift hs)
  have hsum0 : 0 ≤ ∑' p, ‖f p - 1‖ := tsum_nonneg (fun _ => norm_nonneg _)
  have hu : HasSum (fun p => ‖f p - (1 : ℂ)‖) (∑' p, ‖f p - 1‖) := hf.hasSum
  have hv : HasSum (fun p => ‖f p - (1 : ℂ)‖ + ‖(1 : ℂ) - 1‖) (∑' p, ‖f p - 1‖) := by
    simpa using hf.hasSum
  have hb := norm_hasProd_sub_hasProd_le_exp f (fun _ => (1:ℂ)) (∏' p, f p) 1
    (∑' p, ‖f p - 1‖) (∑' p, ‖f p - 1‖) hprod.hasProd hasProd_one hu hv
  have hd : ‖(∏' p, f p) - 1‖ ≤ C*Real.exp C :=
    hb.trans (mul_le_mul hsum (Real.exp_le_exp.mpr hsum) (Real.exp_pos _).le hC)
  have ht := norm_add_le ((∏' p, f p)-1) (1:ℂ)
  simp only [sub_add_cancel, norm_one] at ht
  linarith

/-- Any finite mixture of ordinary and primorial factors has the same
exponential reciprocal-prime norm bound. -/
theorem integerPrimorial_finite_product_norm_bound (m : ℕ) (h : Fin m → ℤ)
    (s : Fin m → ℂ) (P S : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (hs : ∀ i, 0 ≤ (s i).re) :
    ‖∏ p ∈ P, integerPrimorialQuotientFactor m h s S p‖ ≤
      Real.exp (7*(2:ℝ)^m * ∑ p ∈ P, 1/(p:ℝ)) := by
  classical
  rw [Complex.norm_prod]
  calc
    _ ≤ ∏ p ∈ P, Real.exp (7*(2:ℝ)^m / p) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro p hpP
      have hprime := hp p hpP
      have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hprime.two_le
      by_cases hS : p ∈ S
      · have hh := paper_primorial_local_bound m h p s hp2 hs
        have hbound : Real.exp (6*(2:ℝ)^m / p) ≤ Real.exp (7*(2:ℝ)^m / p) := by
          apply Real.exp_le_exp.mpr
          have hm : 0 ≤ (2:ℝ)^m / p := by positivity
          calc
            6*(2:ℝ)^m/p = 6*((2:ℝ)^m/p) := by ring
            _ ≤ 7*((2:ℝ)^m/p) := by linarith
            _ = 7*(2:ℝ)^m/p := by ring
        simpa [integerPrimorialQuotientFactor, paperComparisonFactor, hS, hprime] using hh.trans hbound
      · have hh := integer_exceptional_local_bound m h p s hprime hs
        simpa [integerPrimorialQuotientFactor, hS, hprime] using hh
    _ = Real.exp (∑ p ∈ P, 7*(2:ℝ)^m / p) := by rw [Real.exp_sum]
    _ = _ := by congr 1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring

/-- Complete zero-safe primorial quotient frequency bound in terms of the
combined reciprocal and logarithmic prime sums. -/
theorem integerPrimorialQuotient_product_frequency_bound (m : ℕ) :
    ∃ A B C J M U : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ J ∧ 0 ≤ M ∧ 0 < U ∧
      ∀ (h : Fin m → ℤ) (s : Fin m → ℂ) (δ : ℝ) (K : ℕ) (S : Finset ℕ),
      0 ≤ δ → 1 ≤ K → (∀ i, h i ≠ 0) → (∀ i, 0 ≤ (s i).re) →
      (∀ i, ‖s i‖ ≤ δ) → (∀ p ∈ S, p.Prime) →
      let P := (paperDiscriminant h).natAbs.primeFactors ∪ S
      ‖(∏' p : ℕ, integerPrimorialQuotientFactor m h s S p) -
        (∏' p : ℕ, integerPrimorialQuotientFactor m h (fun _ => 0) S p)‖ ≤
        ((A*δ*(Real.log K*(1+Real.log K))+B/K)*Real.exp (2*C))*
          Real.exp (7*(2:ℝ)^m * ∑ p ∈ P, 1/(p:ℝ)) +
        U*((J*δ*∑ p ∈ P, Real.log p / p)*
          Real.exp (M*∑ p ∈ P, 1/(p:ℝ))) := by
  obtain ⟨A, B, C, hA, hB, hC, hgood⟩ := integerMaskedGood_product_frequency_cutoff m
  obtain ⟨J, M, hJ, hM, hbad⟩ := integerPrimorial_finite_product_frequency_bound m
  obtain ⟨U, hU, hgoodNorm⟩ := integerMaskedGood_tprod_norm_uniform m
  refine ⟨A, B, C, J, M, U, hA, hB, hC, hJ, hM, hU, ?_⟩
  intro h s δ K S hδ hK hshift hs hnorm hS
  let P := (paperDiscriminant h).natAbs.primeFactors ∪ S
  have hp (p : ℕ) (hpP : p ∈ P) : p.Prime := by
    rcases Finset.mem_union.mp hpP with hpD | hpS
    · exact (Nat.mem_primeFactors.mp hpD).1
    · exact hS p hpS
  let Gz := ∏' p : ℕ, integerMaskedGoodFactor m h s S p
  let G0 := ∏' p : ℕ, integerMaskedGoodFactor m h (fun _ => 0) S p
  let Bz := ∏ p ∈ P, integerPrimorialQuotientFactor m h s S p
  let B0 := ∏ p ∈ P, integerPrimorialQuotientFactor m h (fun _ => 0) S p
  have hG := hgood h s δ K S hδ hK hshift hs hnorm
  have hB := hbad h s δ P S hδ hs hnorm hp
  have hG0 : ‖G0‖ ≤ U := hgoodNorm h (fun _ => 0) S hshift (by simp)
  have hBz : ‖Bz‖ ≤ Real.exp (7*(2:ℝ)^m * ∑ p ∈ P, 1/(p:ℝ)) :=
    integerPrimorial_finite_product_norm_bound m h s P S hp hs
  rw [integerPrimorialQuotient_tprod_split m h s S hshift hs,
    integerPrimorialQuotient_tprod_split m h (fun _ => 0) S hshift (by simp)]
  change ‖Gz*Bz-G0*B0‖ ≤ _
  calc
    _ ≤ ‖Gz-G0‖*‖Bz‖ + ‖G0‖*‖Bz-B0‖ := norm_mul_sub_mul_bound _ _ _ _
    _ ≤ _ := by gcongr


#print axioms integerPrimorialQuotient_product_frequency_bound
end GoldbachEvenClasses
