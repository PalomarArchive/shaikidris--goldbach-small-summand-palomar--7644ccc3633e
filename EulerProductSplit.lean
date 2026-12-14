module
public import EulerExceptionalProductVariation
@[expose] public section

namespace PrimeShifts
open Finset

/-- The exceptional Euler product is the finite product over the prime
divisors of the manuscript discriminant. -/
theorem exceptionalPrimeFactor_tprod (m : ℕ) (h : Fin m → ℤ) (s : Fin m → ℂ) :
    (∏' p : ℕ, exceptionalPrimeFactor m h s p) =
      ∏ p ∈ (paperDiscriminant h).natAbs.primeFactors,
        paperSourceFactor m h p s / paperComparisonFactor m h p s := by
  classical
  rw [tprod_eq_prod (s := (paperDiscriminant h).natAbs.primeFactors)]
  · apply Finset.prod_congr rfl
    intro p hp
    simp only [exceptionalPrimeFactor, hp, ↓reduceIte]
  · intro p hp
    simp only [exceptionalPrimeFactor, hp, ↓reduceIte]

/-- The complete quotient product splits into its infinite good-prime
product and finite exceptional-prime product. -/
theorem paperPrimeFactor_tprod_split (m : ℕ) (h : Fin m → ℤ) (s : Fin m → ℂ)
    (hshift : ∀ i, h i ≠ 0) (hs : ∀ i, 0 ≤ (s i).re) :
    (∏' p : ℕ, paperPrimeFactor m h s p) =
      (∏' p : ℕ, goodPrimeFactor m h s p) *
        ∏ p ∈ (paperDiscriminant h).natAbs.primeFactors,
          paperSourceFactor m h p s / paperComparisonFactor m h p s := by
  have heq : paperPrimeFactor m h s =
      fun p => goodPrimeFactor m h s p * exceptionalPrimeFactor m h s p := by
    funext p
    exact paperPrimeFactor_split m h s p
  rw [heq, (goodPrimeFactor_multipliable m h s hshift hs).tprod_mul
    (exceptionalPrimeFactor_multipliable m h s), exceptionalPrimeFactor_tprod]

/-- A zero-safe product comparison for two pairs of complex numbers. -/
theorem norm_mul_sub_mul_bound (x y x' y' : ℂ) :
    ‖x * y - x' * y'‖ ≤ ‖x - x'‖ * ‖y‖ + ‖x'‖ * ‖y - y'‖ := by
  have hid : x*y - x'*y' = (x-x')*y + x'*(y-y') := by ring
  rw [hid]
  calc
    _ ≤ ‖(x-x')*y‖ + ‖x'*(y-y')‖ := norm_add_le _ _
    _ = _ := by rw [norm_mul, norm_mul]

/-- The absolute value of the infinite good-prime product has one uniform
bound depending only on coordinate count. -/
theorem goodPrime_tprod_norm_uniform (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (h : Fin m → ℤ) (s : Fin m → ℂ),
      (∀ i, h i ≠ 0) → (∀ i, 0 ≤ (s i).re) →
      ‖∏' p : ℕ, goodPrimeFactor m h s p‖ ≤ K := by
  obtain ⟨C, hC, hdev⟩ := goodPrime_deviation_uniform m
  refine ⟨1 + C * Real.exp C, by positivity, ?_⟩
  intro h s hshift hs
  let f := goodPrimeFactor m h s
  let U : ℝ := ∑' p, ‖f p - 1‖
  have hsum : Summable (fun p => ‖f p - 1‖) :=
    goodPrimeFactor_summable_deviation m h s hshift hs
  have hU : U ≤ C := hdev h s hshift hs
  have hU0 : 0 ≤ U := tsum_nonneg (fun _ => norm_nonneg _)
  have hprod : HasProd f (∏' p, f p) := (goodPrimeFactor_multipliable m h s hshift hs).hasProd
  have hu : HasSum (fun p => ‖f p - (1 : ℂ)‖) U := hsum.hasSum
  have hv : HasSum (fun p => ‖f p - (1 : ℂ)‖ + ‖(1 : ℂ) - 1‖) U := by
    simpa using hsum.hasSum
  have hb := norm_hasProd_sub_hasProd_le_exp f (fun _ => (1 : ℂ))
    (∏' p, f p) 1 U U hprod hasProd_one hu hv
  have hbound : ‖(∏' p, f p) - 1‖ ≤ C * Real.exp C :=
    hb.trans (mul_le_mul hU (Real.exp_le_exp.mpr hU) (Real.exp_pos _).le hC)
  have ht := norm_add_le ((∏' p, f p) - 1) (1 : ℂ)
  simp only [sub_add_cancel, norm_one] at ht
  linarith

/-- Complete quotient-product frequency comparison, including exceptional
primes and zero factors. The only remaining arithmetic inputs are explicit
reciprocal and logarithmic sums over the discriminant's prime divisors. -/
theorem paperPrime_product_frequency_bound (m : ℕ) :
    ∃ A B C L M U : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ L ∧ 0 ≤ M ∧ 0 < U ∧
      ∀ (h : Fin m → ℤ) (s : Fin m → ℂ) (δ : ℝ) (K : ℕ),
      0 ≤ δ → 1 ≤ K → (∀ i, h i ≠ 0) → (∀ i, 0 ≤ (s i).re) →
      (∀ i, ‖s i‖ ≤ δ) →
      let P := (paperDiscriminant h).natAbs.primeFactors
      ‖(∏' p : ℕ, paperPrimeFactor m h s p) -
        (∏' p : ℕ, paperPrimeFactor m h (fun _ => 0) p)‖ ≤
        ((A * δ * (Real.log K * (1 + Real.log K)) + B / K) * Real.exp (2 * C)) *
          Real.exp (6 * (2 : ℝ)^m * ∑ p ∈ P, 1 / (p : ℝ)) +
        U * ((L * δ * ∑ p ∈ P, Real.log p / p) *
          Real.exp (M * ∑ p ∈ P, 1 / (p : ℝ))) := by
  obtain ⟨A, B, C, hA, hB, hC, hgood⟩ := goodPrime_product_frequency_cutoff m
  obtain ⟨L, M, hL, hM, hbad⟩ := exceptional_product_frequency_bound m
  obtain ⟨U, hU, hgoodNorm⟩ := goodPrime_tprod_norm_uniform m
  refine ⟨A, B, C, L, M, U, hA, hB, hC, hL, hM, hU, ?_⟩
  intro h s δ K hδ hK hshift hs hnorm
  let P := (paperDiscriminant h).natAbs.primeFactors
  have hp (p : ℕ) (hpP : p ∈ P) : 2 ≤ (p : ℝ) := by
    have hpprime := (Nat.mem_primeFactors.mp hpP).1
    exact_mod_cast hpprime.two_le
  let Gz := ∏' p : ℕ, goodPrimeFactor m h s p
  let G0 := ∏' p : ℕ, goodPrimeFactor m h (fun _ => 0) p
  let Bz := ∏ p ∈ P, paperSourceFactor m h p s / paperComparisonFactor m h p s
  let B0 := ∏ p ∈ P, paperSourceFactor m h p (fun _ => 0) /
    paperComparisonFactor m h p (fun _ => 0)
  have hG := hgood h s δ K hδ hK hshift hs hnorm
  have hB := hbad h s δ P hδ hs hnorm hp
  have hG0 : ‖G0‖ ≤ U := hgoodNorm h (fun _ => 0) hshift (by simp)
  have hBz : ‖Bz‖ ≤ Real.exp (6 * (2 : ℝ)^m * ∑ p ∈ P, 1 / (p : ℝ)) :=
    paper_exceptional_product_bound m h s P hp hs
  rw [paperPrimeFactor_tprod_split m h s hshift hs,
    paperPrimeFactor_tprod_split m h (fun _ => 0) hshift (by simp)]
  change ‖Gz * Bz - G0 * B0‖ ≤ _
  calc
    _ ≤ ‖Gz - G0‖ * ‖Bz‖ + ‖G0‖ * ‖Bz - B0‖ := norm_mul_sub_mul_bound _ _ _ _
    _ ≤ _ := by gcongr

#print axioms paperPrime_product_frequency_bound
#print axioms goodPrime_tprod_norm_uniform
#print axioms exceptionalPrimeFactor_tprod
#print axioms paperPrimeFactor_tprod_split
#print axioms norm_mul_sub_mul_bound
end PrimeShifts
