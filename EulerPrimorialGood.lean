module
public import EulerPrimorialVariation
@[expose] public section

namespace PrimeShifts
open Finset

/-- Good-prime product after removing primes already handled by the
finite primorial factor. -/
noncomputable def maskedGoodFactor (m : ℕ) (h : Fin m → ℤ)
    (s : Fin m → ℂ) (S : Finset ℕ) (p : ℕ) : ℂ :=
  if p ∈ S then 1 else goodPrimeFactor m h s p

/-- Restricting good-prime factors preserves the uniform cutoff bound. -/
theorem maskedGood_product_frequency_cutoff (m : ℕ) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (h : Fin m → ℤ) (s : Fin m → ℂ) (δ : ℝ) (K : ℕ) (S : Finset ℕ),
      0 ≤ δ → 1 ≤ K → (∀ i, h i ≠ 0) → (∀ i, 0 ≤ (s i).re) →
      (∀ i, ‖s i‖ ≤ δ) →
      ‖(∏' p : ℕ, maskedGoodFactor m h s S p) -
        (∏' p : ℕ, maskedGoodFactor m h (fun _ => 0) S p)‖ ≤
      (A * δ * (Real.log K * (1 + Real.log K)) + B / K) * Real.exp (2*C) := by
  classical
  obtain ⟨A, B, hA, hB, hcut⟩ := goodPrime_frequency_tsum_cutoff m
  obtain ⟨C, hC, hdev⟩ := goodPrime_deviation_uniform m
  refine ⟨A, B, C, hA, hB, hC, ?_⟩
  intro h s δ K S hδ hK hshift hs hnorm
  let f := maskedGoodFactor m h s S
  let g := maskedGoodFactor m h (fun _ => 0) S
  let F := goodPrimeFactor m h s
  let G := goodPrimeFactor m h (fun _ => 0)
  have hF : Summable (fun p => ‖F p - 1‖) := goodPrimeFactor_summable_deviation m h s hshift hs
  have hG : Summable (fun p => ‖G p - 1‖) := goodPrimeFactor_summable_deviation m h _ hshift (by simp)
  have hf_le (p : ℕ) : ‖f p - 1‖ ≤ ‖F p - 1‖ := by
    by_cases hp : p ∈ S <;> simp [f, F, maskedGoodFactor, hp]
  have hg_le (p : ℕ) : ‖g p - 1‖ ≤ ‖G p - 1‖ := by
    by_cases hp : p ∈ S <;> simp [g, G, maskedGoodFactor, hp]
  have hd_le (p : ℕ) : ‖f p - g p‖ ≤ ‖F p - G p‖ := by
    by_cases hp : p ∈ S <;> simp [f, g, F, G, maskedGoodFactor, hp]
  have hf : Summable (fun p => ‖f p - 1‖) := hF.of_nonneg_of_le (fun _ => norm_nonneg _) hf_le
  have hg : Summable (fun p => ‖g p - 1‖) := hG.of_nonneg_of_le (fun _ => norm_nonneg _) hg_le
  have hdiffFull : Summable (fun p => ‖F p - G p‖) := by
    apply (hF.add hG).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro p
    have hh := norm_sub_le (F p - 1) (G p - 1)
    have hid : (F p - 1) - (G p - 1) = F p - G p := by ring
    rw [hid] at hh
    exact hh
  have hdiff : Summable (fun p => ‖f p - g p‖) :=
    hdiffFull.of_nonneg_of_le (fun _ => norm_nonneg _) hd_le
  have hU : (∑' p, ‖f p - g p‖) ≤
      A * δ * (Real.log K * (1 + Real.log K)) + B/K := by
    calc
      _ ≤ ∑' p, ‖F p - G p‖ := Summable.tsum_le_tsum hd_le hdiff hdiffFull
      _ ≤ _ := hcut h s δ K hδ hK hshift hs hnorm
  have hV : (∑' p, (‖f p - 1‖ + ‖g p - 1‖)) ≤ 2*C := by
    rw [Summable.tsum_add hf hg]
    have h1 : (∑' p, ‖f p - 1‖) ≤ ∑' p, ‖F p - 1‖ := Summable.tsum_le_tsum hf_le hf hF
    have h0 : (∑' p, ‖g p - 1‖) ≤ ∑' p, ‖G p - 1‖ := Summable.tsum_le_tsum hg_le hg hG
    have h1' := hdev h s hshift hs
    have h0' := hdev h (fun _ => 0) hshift (by simp)
    linarith
  have hfp : Multipliable f := by
    have hh := multipliable_one_add_of_summable hf
    convert hh using 1
    funext p
    ring
  have hgp : Multipliable g := by
    have hh := multipliable_one_add_of_summable hg
    convert hh using 1
    funext p
    ring
  have hU0 : 0 ≤ ∑' p, ‖f p - g p‖ := tsum_nonneg (fun _ => norm_nonneg _)
  have hh := norm_hasProd_sub_hasProd_le_exp f g (∏' p, f p) (∏' p, g p)
    (∑' p, ‖f p - g p‖) (∑' p, (‖f p - 1‖ + ‖g p - 1‖))
    hfp.hasProd hgp.hasProd hdiff.hasSum (hf.add hg).hasSum
  exact hh.trans (mul_le_mul hU (Real.exp_le_exp.mpr hV) (Real.exp_pos _).le (hU0.trans hU))

/-- The modified quotient splits into a masked good-prime product and the
finite union of primorial and discriminant primes. -/
theorem primorialQuotient_tprod_split (m : ℕ) (h : Fin m → ℤ)
    (s : Fin m → ℂ) (S : Finset ℕ) (hshift : ∀ i, h i ≠ 0)
    (hs : ∀ i, 0 ≤ (s i).re) :
    (∏' p : ℕ, primorialQuotientFactor m h s S p) =
      (∏' p : ℕ, maskedGoodFactor m h s S p) *
        ∏ p ∈ ((paperDiscriminant h).natAbs.primeFactors ∪ S),
          primorialQuotientFactor m h s S p := by
  classical
  let P := (paperDiscriminant h).natAbs.primeFactors
  let Q := P ∪ S
  let f := maskedGoodFactor m h s S
  let g := fun p => if p ∈ Q then primorialQuotientFactor m h s S p else 1
  have hf : Multipliable f := by
    exact multipliable_finite_override (goodPrimeFactor m h s) (fun _ => 1) S
      (goodPrimeFactor_summable_deviation m h s hshift hs)
  have hg : Multipliable g := by
    apply multipliable_of_hasFiniteMulSupport
    apply (Finset.finite_toSet Q).subset
    intro p hp
    by_contra hn
    change g p ≠ 1 at hp
    change p ∉ Q at hn
    simp [g, hn] at hp
  have heq : primorialQuotientFactor m h s S = fun p => f p * g p := by
    funext p
    by_cases hpS : p ∈ S
    · have hpQ : p ∈ Q := mem_union_right P hpS
      simp [f, g, maskedGoodFactor, hpS, hpQ]
    · by_cases hpP : p ∈ P
      · have hpQ : p ∈ Q := mem_union_left S hpP
        have hpDiv := (mem_paperExceptionalPrimes_iff h p).mp hpP
        simp [f, g, maskedGoodFactor, goodPrimeFactor, hpS, hpQ, hpDiv.2]
      · have hpQ : p ∉ Q := by simp [Q, hpP, hpS]
        have hsplit := paperPrimeFactor_split m h s p
        have he : exceptionalPrimeFactor m h s p = 1 := by
          change (if p ∈ P then _ else _) = 1
          simp [hpP]
        simp only [he, mul_one] at hsplit
        simpa [f, g, maskedGoodFactor, primorialQuotientFactor, hpS, hpQ] using hsplit
  conv_lhs => rw [heq]
  rw [hf.tprod_mul hg]
  congr 1
  rw [tprod_eq_prod (s := Q)]
  · apply Finset.prod_congr rfl
    intro p hp
    simp [g, hp]
  · intro p hp
    simp [g, hp]

#print axioms primorialQuotient_tprod_split
#print axioms maskedGood_product_frequency_cutoff
end PrimeShifts
