module
public import Goldbach.IntegerGoodInfiniteVariation
public import EulerPrimorialGood
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- Good-prime product after removing primes already handled by the
finite primorial factor. -/
noncomputable def integerMaskedGoodFactor (m : ℕ) (h : Fin m → ℤ)
    (s : Fin m → ℂ) (S : Finset ℕ) (p : ℕ) : ℂ :=
  if p ∈ S then 1 else integerGoodPrimeFactor m h s p

/-- Restricting good-prime factors preserves the uniform cutoff bound. -/
theorem integerMaskedGood_product_frequency_cutoff (m : ℕ) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (h : Fin m → ℤ) (s : Fin m → ℂ) (δ : ℝ) (K : ℕ) (S : Finset ℕ),
      0 ≤ δ → 1 ≤ K → (∀ i, h i ≠ 0) → (∀ i, 0 ≤ (s i).re) →
      (∀ i, ‖s i‖ ≤ δ) →
      ‖(∏' p : ℕ, integerMaskedGoodFactor m h s S p) -
        (∏' p : ℕ, integerMaskedGoodFactor m h (fun _ => 0) S p)‖ ≤
      (A * δ * (Real.log K * (1 + Real.log K)) + B / K) * Real.exp (2*C) := by
  classical
  obtain ⟨A, B, hA, hB, hcut⟩ := integerGoodPrime_frequency_tsum_cutoff m
  obtain ⟨C, hC, hdev⟩ := integerGoodPrime_deviation_uniform m
  refine ⟨A, B, C, hA, hB, hC, ?_⟩
  intro h s δ K S hδ hK hshift hs hnorm
  let f := integerMaskedGoodFactor m h s S
  let g := integerMaskedGoodFactor m h (fun _ => 0) S
  let F := integerGoodPrimeFactor m h s
  let G := integerGoodPrimeFactor m h (fun _ => 0)
  have hF : Summable (fun p => ‖F p - 1‖) := integerGoodPrimeFactor_summable_deviation m h s hshift hs
  have hG : Summable (fun p => ‖G p - 1‖) := integerGoodPrimeFactor_summable_deviation m h _ hshift (by simp)
  have hf_le (p : ℕ) : ‖f p - 1‖ ≤ ‖F p - 1‖ := by
    by_cases hp : p ∈ S <;> simp [f, F, integerMaskedGoodFactor, hp]
  have hg_le (p : ℕ) : ‖g p - 1‖ ≤ ‖G p - 1‖ := by
    by_cases hp : p ∈ S <;> simp [g, G, integerMaskedGoodFactor, hp]
  have hd_le (p : ℕ) : ‖f p - g p‖ ≤ ‖F p - G p‖ := by
    by_cases hp : p ∈ S <;> simp [f, g, F, G, integerMaskedGoodFactor, hp]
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


#print axioms integerMaskedGood_product_frequency_cutoff
end GoldbachEvenClasses
