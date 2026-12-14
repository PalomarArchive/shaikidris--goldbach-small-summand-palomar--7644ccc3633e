module
public import Goldbach.IntegerLocalFrequency
public import Goldbach.IntegerQuotientDeviation
public import EulerPrimorialVariation
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- Quotient factor with primorial primes replaced by the inverse comparison
factor and nonprimes replaced by one. -/
noncomputable def integerPrimorialQuotientFactor (m : ℕ) (h : Fin m → ℤ)
    (s : Fin m → ℂ) (S : Finset ℕ) (p : ℕ) : ℂ :=
  if p.Prime then
    if p ∈ S then (paperComparisonFactor m h p s)⁻¹
    else integerSourceFactor m h p s / paperComparisonFactor m h p s
  else 1

theorem integerPrimorial_finite_product_frequency_bound (m : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (h : Fin m → ℤ) (s : Fin m → ℂ) (δ : ℝ) (P S : Finset ℕ),
      0 ≤ δ → (∀ i, 0 ≤ (s i).re) → (∀ i, ‖s i‖ ≤ δ) →
      (∀ p ∈ P, p.Prime) →
      ‖(∏ p ∈ P, integerPrimorialQuotientFactor m h s S p) -
        (∏ p ∈ P, integerPrimorialQuotientFactor m h (fun _ => 0) S p)‖ ≤
      (A * δ * ∑ p ∈ P, Real.log p / p) *
        Real.exp (B * ∑ p ∈ P, 1 / (p : ℝ)) := by
  classical
  obtain ⟨A₀, hA₀, hf₀⟩ := integer_local_frequency_variation m
  obtain ⟨A₁, hA₁, hf₁⟩ := paper_primorial_local_frequency_variation m
  obtain ⟨C₀, hC₀, hd₀⟩ := integer_local_uniform_deviation m
  obtain ⟨C₁, hC₁, hd₁⟩ := paper_primorial_local_deviation m
  let A := max A₀ A₁
  let C := max C₀ C₁
  have hA : 0 ≤ A := hA₀.trans (le_max_left _ _)
  have hC : 0 ≤ C := hC₀.trans (le_max_left _ _)
  refine ⟨A, 2*C, hA, by positivity, ?_⟩
  intro h s δ P S hδ hs hnorm hp
  let f := integerPrimorialQuotientFactor m h s S
  let g := integerPrimorialQuotientFactor m h (fun _ => 0) S
  have hfreq (p : ℕ) (hpP : p ∈ P) : ‖f p - g p‖ ≤ A * δ * Real.log p / p := by
    have hprime := hp p hpP
    have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hprime.two_le
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    by_cases hS : p ∈ S
    · have hh := hf₁ h p s δ hp2 hδ hs hnorm
      have hcoef : A₁ * δ * Real.log p / p ≤ A * δ * Real.log p / p := by
        gcongr
        exact le_max_right _ _
      simpa [f, g, integerPrimorialQuotientFactor, hS, hprime] using hh.trans hcoef
    · have hh := hf₀ h p s δ hp2 hδ hs hnorm
      have hcoef : A₀ * δ * Real.log p / p ≤ A * δ * Real.log p / p := by
        gcongr
        exact le_max_left _ _
      simpa [f, g, integerPrimorialQuotientFactor, hS, hprime] using hh.trans hcoef
  have hdev (v : Fin m → ℂ) (hv : ∀ i, 0 ≤ (v i).re) (p : ℕ) (hpP : p ∈ P) :
      ‖integerPrimorialQuotientFactor m h v S p - 1‖ ≤ C / p := by
    have hprime := hp p hpP
    have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hprime.two_le
    by_cases hS : p ∈ S
    · have hh := hd₁ h p v hp2 hv
      have hcoef : C₁ / (p:ℝ) ≤ C / p := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
      simpa [integerPrimorialQuotientFactor, hS, hprime] using hh.trans hcoef
    · have hh := hd₀ h p v hp2 hv
      have hcoef : C₀ / (p:ℝ) ≤ C / p := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
      simpa [integerPrimorialQuotientFactor, hS, hprime] using hh.trans hcoef
  have hU : (∑ p ∈ P, ‖f p - g p‖) ≤ A*δ*∑ p ∈ P, Real.log p / p := by
    calc
      _ ≤ ∑ p ∈ P, (A*δ)*(Real.log p / p) := by
        apply Finset.sum_le_sum
        intro p hpP
        have hh := hfreq p hpP
        convert hh using 1; ring
      _ = _ := by rw [Finset.mul_sum]
  have hV : (∑ p ∈ P, (‖f p - 1‖ + ‖g p - 1‖)) ≤
      (2*C)*∑ p ∈ P, 1/(p:ℝ) := by
    calc
      _ ≤ ∑ p ∈ P, (2*C)*(1/(p:ℝ)) := by
        apply Finset.sum_le_sum
        intro p hpP
        have hf := hdev s hs p hpP
        have hg := hdev (fun _ => 0) (by simp) p hpP
        change ‖f p - 1‖ ≤ C/p at hf
        change ‖g p - 1‖ ≤ C/p at hg
        calc
          _ ≤ C/(p:ℝ)+C/p := add_le_add hf hg
          _ = _ := by ring
      _ = _ := by rw [Finset.mul_sum]
  have hU0 : 0 ≤ ∑ p ∈ P, ‖f p - g p‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hb := norm_prod_sub_prod_le_exp P f g
  exact hb.trans (mul_le_mul hU (Real.exp_le_exp.mpr hV) (Real.exp_pos _).le (hU0.trans hU))


#print axioms integerPrimorial_finite_product_frequency_bound
end GoldbachEvenClasses
