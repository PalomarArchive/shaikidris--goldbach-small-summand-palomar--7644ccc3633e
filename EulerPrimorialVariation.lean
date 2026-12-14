module
public import EulerPrimorialOverride
public import EulerExceptionalProductVariation
@[expose] public section

namespace PrimeShifts
open Finset

/-- The inverse comparison factor used at a primorial prime has the same
uniform frequency variation as the ordinary source quotient. -/
theorem paper_primorial_local_frequency_variation (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : Fin m → ℤ) (p : ℕ) (s : Fin m → ℂ) (δ : ℝ),
      2 ≤ (p : ℝ) → 0 ≤ δ → (∀ i, 0 ≤ (s i).re) → (∀ i, ‖s i‖ ≤ δ) →
      ‖(paperComparisonFactor m h p s)⁻¹ -
        (paperComparisonFactor m h p (fun _ => 0))⁻¹‖ ≤
        C * δ * Real.log p / p := by
  classical
  obtain ⟨C, hC, hc⟩ := primeSource_quotient_uniform_variation m
  refine ⟨2*C, by positivity, ?_⟩
  intro h p s δ hp hδ hs hnorm
  have hp0 : 0 < (p : ℝ) := by linarith
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  let z : Fin m → ℂ := fun i => ((p : ℝ) : ℂ)^(-s i)
  let v : Fin m → ℂ := fun _ => 1
  let O := (shiftSubsetFamily h).filter (fun U => ¬Even U.card)
  let E := (shiftSubsetFamily h).filter (fun U => Even U.card)
  let ε : ℝ := 2 * Real.log p * δ
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hz : ∀ i, ‖z i‖ ≤ 1 := fun i => primePower_norm_le_one p (s i) (by linarith) (hs i)
  have hv : ∀ i, ‖v i‖ ≤ 1 := fun _ => by simp [v]
  have hzv : ∀ i, ‖z i - v i‖ ≤ ε := by
    intro i
    have hh := primePower_frequency_bound p (s i) (by linarith) (hs i)
    have hc : 0 ≤ 2 * Real.log p := by positivity
    exact hh.trans (mul_le_mul_of_nonneg_left (hnorm i) hc)
  have hb := hc ∅ O E z v p ε hp hε hz hv hzv
  have hcompz : localComparison O E (fun U => ∏ i ∈ U, z i) p =
      paperComparisonFactor m h p s := localComparison_as_paper_product h s p hp0
  have hcompv : localComparison O E (fun U => ∏ i ∈ U, v i) p =
      paperComparisonFactor m h p (fun _ => 0) := by
    have hh := localComparison_as_paper_product h (fun _ => 0) p hp0
    simpa [v, O, E, paperComparisonFactor] using hh
  rw [hcompz, hcompv] at hb
  simp only [primeSourceFamily, sum_empty, zero_div, add_zero, one_div] at hb
  convert hb using 1
  dsimp [ε]
  ring

/-- Uniform reciprocal-prime deviation of a primorial comparison inverse. -/
theorem paper_primorial_local_deviation (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : Fin m → ℤ) (p : ℕ) (s : Fin m → ℂ),
      2 ≤ (p : ℝ) → (∀ i, 0 ≤ (s i).re) →
      ‖(paperComparisonFactor m h p s)⁻¹ - 1‖ ≤ C / p := by
  classical
  obtain ⟨C, hC, hc⟩ := primeSource_quotient_uniform_deviation m
  refine ⟨C, hC, ?_⟩
  intro h p s hp hs
  have hp0 : 0 < (p : ℝ) := by linarith
  let z : Fin m → ℂ := fun i => ((p : ℝ) : ℂ)^(-s i)
  let O := (shiftSubsetFamily h).filter (fun U => ¬Even U.card)
  let E := (shiftSubsetFamily h).filter (fun U => Even U.card)
  have hz : ∀ i, ‖z i‖ ≤ 1 := fun i => primePower_norm_le_one p (s i) (by linarith) (hs i)
  have hb := hc ∅ O E z p hp hz
  have hcomp : localComparison O E (fun U => ∏ i ∈ U, z i) p = paperComparisonFactor m h p s :=
    localComparison_as_paper_product h s p hp0
  rw [hcomp] at hb
  simpa [primeSourceFamily] using hb

/-- Uniform variation for any finite collection of primes with any subset
of factors modified by the primorial, including zero factors. -/
theorem primorial_finite_product_frequency_bound (m : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (h : Fin m → ℤ) (s : Fin m → ℂ) (δ : ℝ) (P S : Finset ℕ),
      0 ≤ δ → (∀ i, 0 ≤ (s i).re) → (∀ i, ‖s i‖ ≤ δ) →
      (∀ p ∈ P, p.Prime) →
      ‖(∏ p ∈ P, primorialQuotientFactor m h s S p) -
        (∏ p ∈ P, primorialQuotientFactor m h (fun _ => 0) S p)‖ ≤
      (A * δ * ∑ p ∈ P, Real.log p / p) *
        Real.exp (B * ∑ p ∈ P, 1 / (p : ℝ)) := by
  classical
  obtain ⟨A₀, hA₀, hf₀⟩ := paper_local_frequency_variation m
  obtain ⟨A₁, hA₁, hf₁⟩ := paper_primorial_local_frequency_variation m
  obtain ⟨C₀, hC₀, hd₀⟩ := paper_local_uniform_deviation m
  obtain ⟨C₁, hC₁, hd₁⟩ := paper_primorial_local_deviation m
  let A := max A₀ A₁
  let C := max C₀ C₁
  have hA : 0 ≤ A := hA₀.trans (le_max_left _ _)
  have hC : 0 ≤ C := hC₀.trans (le_max_left _ _)
  refine ⟨A, 2*C, hA, by positivity, ?_⟩
  intro h s δ P S hδ hs hnorm hp
  let f := primorialQuotientFactor m h s S
  let g := primorialQuotientFactor m h (fun _ => 0) S
  have hfreq (p : ℕ) (hpP : p ∈ P) : ‖f p - g p‖ ≤ A * δ * Real.log p / p := by
    have hprime := hp p hpP
    have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hprime.two_le
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    by_cases hS : p ∈ S
    · have hh := hf₁ h p s δ hp2 hδ hs hnorm
      have hcoef : A₁ * δ * Real.log p / p ≤ A * δ * Real.log p / p := by
        gcongr
        exact le_max_right _ _
      simpa [f, g, primorialQuotientFactor, paperComparisonExtended, hS, hprime] using hh.trans hcoef
    · have hh := hf₀ h p s δ hp2 hδ hs hnorm
      have hcoef : A₀ * δ * Real.log p / p ≤ A * δ * Real.log p / p := by
        gcongr
        exact le_max_left _ _
      simpa [f, g, primorialQuotientFactor, paperPrimeFactor, hS, hprime] using hh.trans hcoef
  have hdev (v : Fin m → ℂ) (hv : ∀ i, 0 ≤ (v i).re) (p : ℕ) (hpP : p ∈ P) :
      ‖primorialQuotientFactor m h v S p - 1‖ ≤ C / p := by
    have hprime := hp p hpP
    have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hprime.two_le
    by_cases hS : p ∈ S
    · have hh := hd₁ h p v hp2 hv
      have hcoef : C₁ / (p:ℝ) ≤ C / p := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
      simpa [primorialQuotientFactor, paperComparisonExtended, hS, hprime] using hh.trans hcoef
    · have hh := hd₀ h p v hp2 hv
      have hcoef : C₀ / (p:ℝ) ≤ C / p := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
      simpa [primorialQuotientFactor, paperPrimeFactor, hS, hprime] using hh.trans hcoef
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

#print axioms primorial_finite_product_frequency_bound
#print axioms paper_primorial_local_frequency_variation
#print axioms paper_primorial_local_deviation
end PrimeShifts
