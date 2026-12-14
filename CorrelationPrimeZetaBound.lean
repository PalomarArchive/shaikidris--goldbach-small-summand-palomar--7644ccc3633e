module
public import CorrelationAbsoluteLocal
public import ShiftPNT.IEANTN.Mertens
@[expose] public section

namespace PrimeShifts
open Finset
open scoped ArithmeticFunction.vonMangoldt

/-- A finite sum of p^(-s) over primes is bounded by log ζ(s), for s>1. -/
theorem primePseries_sum_le_log_zeta (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (r : ℝ) (hr : 1 < r) :
    (∑ p ∈ P, 1 / (p:ℝ)^r) ≤ Real.log (riemannZeta (r:ℂ)).re := by
  classical
  let f : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n /
    ((n:ℝ)^r * Real.log n)
  let g : ℕ → ℝ := fun n => 1 / (n:ℝ)^r
  have hf0 (n : ℕ) : 0 ≤ f n := by
    by_cases hn : n = 0
    · simp [f, hn]
    · have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.log_nonneg hn1))
  have hg : Summable g := (Real.summable_one_div_nat_rpow).mpr hr
  have hfg (n : ℕ) : f n ≤ g n := by
    by_cases hn : n ≤ 1
    · interval_cases n <;> (simp [f, g]; try positivity)
    · have hn2 : 2 ≤ n := by omega
      have hnreal : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
      have hn0 : (0:ℝ) < n := by linarith
      have hlog : 0 < Real.log n := Real.log_pos hnreal
      have hpow : 0 < (n:ℝ)^r := Real.rpow_pos_of_pos hn0 _
      calc
        f n ≤ Real.log n / ((n:ℝ)^r * Real.log n) :=
          div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (by positivity)
        _ = g n := by dsimp [g]; field_simp
  have hf : Summable f := hg.of_nonneg_of_le hf0 hfg
  have hsum : (∑ p ∈ P, 1/(p:ℝ)^r) = ∑ p ∈ P, f p := by
    apply Finset.sum_congr rfl
    intro p hp
    have hprime := hP p hp
    have hp1 : (1:ℝ) < p := by exact_mod_cast hprime.one_lt
    have hp0 : (0:ℝ) < p := by linarith
    have hlog := Real.log_pos hp1
    have hpow : 0 < (p:ℝ)^r := Real.rpow_pos_of_pos hp0 _
    dsimp [f]
    rw [ArithmeticFunction.vonMangoldt_apply_prime hprime]
    field_simp
  rw [hsum, Mertens.log_zeta_eq_sum r hr]
  exact hf.sum_le_tsum P (fun n hn => hf0 n)

/-- The pole normalization bounds ζ(1+δ) by a constant over δ for small
positive δ. -/
theorem zeta_real_near_one_upper :
    ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < r →
      (riemannZeta ((1+δ:ℝ):ℂ)).re ≤ C/δ := by
  obtain ⟨r, C, hr, hC, hpole⟩ := zeta_normalized_pole_uniform
  refine ⟨min r 1, 1+C, lt_min hr (by norm_num), by linarith, ?_⟩
  intro δ hδ hδr
  have hδr' : δ < r := lt_of_lt_of_le hδr (min_le_left _ _)
  have hδ1 : δ ≤ 1 := le_of_lt (lt_of_lt_of_le hδr (min_le_right _ _))
  have hδc : (δ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hδ)
  have hnorm : ‖(δ:ℂ)‖ = δ := by simp [Real.norm_eq_abs, abs_of_pos hδ]
  have hnear := hpole (δ:ℂ) hδc (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ] using hδr')
  rw [hnorm] at hnear
  have htotal : ‖(δ:ℂ) * riemannZeta (1+(δ:ℂ))‖ ≤ 1+C*δ := by
    have ht := norm_add_le ((δ:ℂ)*riemannZeta (1+(δ:ℂ))-1) (1:ℂ)
    simp only [sub_add_cancel, norm_one] at ht
    linarith
  have hre : δ * (riemannZeta (1+(δ:ℂ))).re ≤
      ‖(δ:ℂ) * riemannZeta (1+(δ:ℂ))‖ := by
    simpa using Complex.re_le_norm ((δ:ℂ) * riemannZeta (1+(δ:ℂ)))
  apply (le_div_iff₀ hδ).2
  have ht := mul_le_mul_of_nonneg_left hδ1 hC
  push_cast
  linarith

/-- For small positive σ, the absolute local product has a polynomial
bound in 1/σ, uniformly over the shifts, imaginary frequencies and cutoff. -/
theorem primeLocalAbsoluteProduct_polynomial (m : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧
      ∀ (σ : ℝ), 0 < σ → σ < r → ∀ (h : Fin m → ℤ)
      (P : Finset ℕ) (_hP : ∀ p ∈ P, p.Prime) (s : Fin m → ℂ),
      (∀ i, σ ≤ (s i).re) →
      (∏ p ∈ P, primeLocalAbsoluteSum h p s) ≤
        (C/σ)^(2^(m+1) : ℕ) := by
  obtain ⟨r, C, hr, hC, hzeta⟩ := zeta_real_near_one_upper
  refine ⟨r, C, hr, hC, ?_⟩
  intro σ hσ hσr h P hP s hs
  let N : ℕ := 2^(m+1)
  let c : ℝ := (2:ℝ)^(m+1)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hN : (N:ℝ) = c := by dsimp [N,c]; push_cast; rfl
  have hζpos : 0 < (riemannZeta ((1+σ:ℝ):ℂ)).re :=
    riemannZeta_re_pos_of_one_lt (by linarith)
  have hζupper := hzeta σ hσ hσr
  have hCpos : 0 < C := by linarith
  have hratio : 0 < C/σ := div_pos hCpos hσ
  have hlog := Real.log_le_log hζpos hζupper
  have hpseries := primePseries_sum_le_log_zeta P hP (1+σ) (by linarith)
  calc
    _ ≤ ∏ p ∈ P, Real.exp (c * (1/(p:ℝ)^(1+σ))) := by
      apply Finset.prod_le_prod₀ (fun p hp => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
      intro p hp
      change primeLocalAbsoluteSum h p s ≤ _
      have hlocal := primeLocalAbsoluteSum_pseries_bound h p (hP p hp) s σ hσ.le hs
      have hexp := Real.add_one_le_exp (c * (1/(p:ℝ)^(1+σ)))
      change primeLocalAbsoluteSum h p s ≤ Real.exp ((2:ℝ)^(m+1) * (1/(p:ℝ)^(1+σ)))
      calc
        _ ≤ 1 + (2:ℝ)^(m+1) / (p:ℝ)^(1+σ) := hlocal
        _ = (2:ℝ)^(m+1) * (1/(p:ℝ)^(1+σ)) + 1 := by ring
        _ ≤ _ := by simpa [c] using hexp
    _ = Real.exp (c * ∑ p ∈ P, 1/(p:ℝ)^(1+σ)) := by
      rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ Real.exp (c * Real.log (riemannZeta ((1+σ:ℝ):ℂ)).re) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpseries hc)
    _ ≤ Real.exp (c * Real.log (C/σ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog hc)
    _ = (C/σ)^N := by
      rw [← hN, Real.exp_nat_mul, Real.exp_log hratio]

#print axioms primeLocalAbsoluteProduct_polynomial
#print axioms zeta_real_near_one_upper
#print axioms primePseries_sum_le_log_zeta
end PrimeShifts
