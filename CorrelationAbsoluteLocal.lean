module
public import CorrelationChoiceWeights
public import Mathlib.Analysis.PSeries
@[expose] public section

namespace PrimeShifts
open Finset

/-- Every nonempty group of Fourier coordinates gains at least one power
p^(-σ), uniformly in its size and in the imaginary frequencies. -/
theorem prime_subset_frequency_bound {m : ℕ} (p : ℕ) (hp : p.Prime)
    (s : Fin m → ℂ) (σ : ℝ) (hσ : 0 ≤ σ)
    (hs : ∀ i, σ ≤ (s i).re) (B : Finset (Fin m)) (hB : B.Nonempty) :
    ‖((p:ℝ):ℂ)^(-(∑ i ∈ B, s i))‖ ≤ (p:ℝ)^(-σ) := by
  obtain ⟨i, hi⟩ := hB
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hsum : σ ≤ ∑ i ∈ B, (s i).re := by
    have hsingle := Finset.single_le_sum (s := B) (f := fun i => (s i).re)
      (fun j hj => (hσ.trans (hs j))) hi
    exact (hs i).trans hsingle
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hp0]
  apply Real.rpow_le_rpow_of_exponent_le hp1
  simp only [Complex.neg_re, Complex.re_sum]
  linarith

/-- Norm-sum of the actual single-prime density contributions. -/
noncomputable def primeLocalAbsoluteSum {m : ℕ} (h : Fin m → ℤ) (p : ℕ)
    (s : Fin m → ℂ) : ℝ :=
  ∑ B ∈ (Finset.univ : Finset (Fin m)).powerset,
    ‖(-1 : ℂ)^B.card * ((p:ℝ):ℂ)^(-(∑ i ∈ B, s i)) *
      (primeTupleDensity h (primeDivisorTuple p B) : ℂ)‖

/-- Each nonempty local choice is bounded by the common p^(-σ)/(p-1)
envelope, independently of the shifts and residue collisions. -/
theorem primeLocalAbsoluteSum_bound {m : ℕ} (h : Fin m → ℤ) (p : ℕ) (hp : p.Prime)
    (s : Fin m → ℂ) (σ : ℝ) (hσ : 0 ≤ σ) (hs : ∀ i, σ ≤ (s i).re) :
    primeLocalAbsoluteSum h p s ≤ 1 + (2:ℝ)^m * ((p:ℝ)^(-σ) / ((p:ℝ)-1)) := by
  classical
  let U := (Finset.univ : Finset (Fin m)).powerset
  let E := U.erase ∅
  let f := fun B : Finset (Fin m) =>
    ‖(-1 : ℂ)^B.card * ((p:ℝ):ℂ)^(-(∑ i ∈ B, s i)) *
      (primeTupleDensity h (primeDivisorTuple p B) : ℂ)‖
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpden : 0 < (p:ℝ)-1 := by linarith
  have hpow : 0 ≤ (p:ℝ)^(-σ) := Real.rpow_nonneg (by positivity) _
  have hempty : f ∅ = 1 := by simp [f, primeTupleDensity_empty]
  have hterm (B : Finset (Fin m)) (hB : B ≠ ∅) :
      f B ≤ (p:ℝ)^(-σ) / ((p:ℝ)-1) := by
    have hnon : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB
    have hw := prime_subset_frequency_bound p hp s σ hσ hs B hnon
    have hd := primeTupleDensity_primeDivisorTuple h p hp B hnon
    by_cases hallow : B ∈ residueSubsetFamily h p
    · simp only [hallow, ↓reduceIte] at hd
      dsimp only [f]
      rw [hd, norm_mul, norm_mul, norm_pow]
      simp only [norm_neg, norm_one, one_pow, one_mul, Complex.norm_real]
      have hp1 : 1 ≤ p := hp.one_le
      rw [Nat.cast_sub hp1]
      have habs : |(1:ℝ) / ((p:ℝ)-1)| = 1 / ((p:ℝ)-1) := abs_of_nonneg (by positivity)
      simp only [Nat.cast_one, Real.norm_eq_abs]
      rw [habs]
      exact mul_le_mul_of_nonneg_right hw (by positivity) |>.trans_eq (by ring)
    · simp only [hallow, ↓reduceIte] at hd
      simp [f, hd, div_nonneg hpow hpden.le]
  have hcard : (E.card : ℝ) ≤ (2:ℝ)^m := by
    have hh : E.card ≤ U.card := by simpa [E] using (Finset.card_erase_le (s := U) (a := ∅))
    have hU : U.card = 2^m := by simp [U]
    have ht : E.card ≤ 2^m := hh.trans_eq hU
    exact_mod_cast ht
  have hsum : (∑ B ∈ E, f B) ≤ (2:ℝ)^m * ((p:ℝ)^(-σ) / ((p:ℝ)-1)) := by
    calc
      _ ≤ ∑ _B ∈ E, ((p:ℝ)^(-σ) / ((p:ℝ)-1)) := by
        apply Finset.sum_le_sum
        intro B hB
        exact hterm B (Finset.mem_erase.mp hB).1
      _ = (E.card : ℝ) * ((p:ℝ)^(-σ) / ((p:ℝ)-1)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (div_nonneg hpow hpden.le)
  have hsplit := Finset.sum_erase_add (s := U) (f := f) (a := ∅) (by simp [U])
  change (∑ B ∈ E, f B) + f ∅ = (∑ B ∈ U, f B) at hsplit
  change (∑ B ∈ U, f B) ≤ _
  rw [← hsplit, hempty]
  linarith

/-- A summable p-series envelope for the local absolute sum. -/
theorem primeLocalAbsoluteSum_pseries_bound {m : ℕ} (h : Fin m → ℤ) (p : ℕ)
    (hp : p.Prime) (s : Fin m → ℂ) (σ : ℝ) (hσ : 0 ≤ σ)
    (hs : ∀ i, σ ≤ (s i).re) :
    primeLocalAbsoluteSum h p s ≤ 1 + (2:ℝ)^(m+1) / (p:ℝ)^(1+σ) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have hpden : 0 < (p:ℝ)-1 := by linarith
  have hpow : 0 ≤ (p:ℝ)^(-σ) := Real.rpow_nonneg hp0.le _
  have hinv : 1 / ((p:ℝ)-1) ≤ 2 / p := by
    apply (div_le_div_iff₀ hpden hp0).2
    linarith
  have hgain : (p:ℝ)^(-σ) / ((p:ℝ)-1) ≤ 2 / (p:ℝ)^(1+σ) := by
    calc
      _ ≤ (p:ℝ)^(-σ) * (2/p) := by
        simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_left hinv hpow
      _ = 2 / (p:ℝ)^(1+σ) := by
        rw [Real.rpow_add hp0, Real.rpow_one, Real.rpow_neg hp0.le]
        ring
  have hh := primeLocalAbsoluteSum_bound h p hp s σ hσ hs
  calc
    _ ≤ 1 + (2:ℝ)^m * ((p:ℝ)^(-σ) / ((p:ℝ)-1)) := hh
    _ ≤ 1 + (2:ℝ)^m * (2 / (p:ℝ)^(1+σ)) := by gcongr
    _ = _ := by rw [pow_succ]; ring

/-- A prime-cutoff-independent absolute product bound. -/
theorem primeLocalAbsoluteProduct_bound {m : ℕ} (h : Fin m → ℤ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (s : Fin m → ℂ)
    (σ : ℝ) (hσ : 0 < σ) (hs : ∀ i, σ ≤ (s i).re) :
    (∏ p ∈ P, primeLocalAbsoluteSum h p s) ≤
      Real.exp ((2:ℝ)^(m+1) * ∑' n : ℕ, 1 / (n:ℝ)^(1+σ)) := by
  classical
  let c : ℝ := (2:ℝ)^(m+1)
  let g : ℕ → ℝ := fun n => 1 / (n:ℝ)^(1+σ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hg : Summable g := (Real.summable_one_div_nat_rpow).mpr (by linarith)
  have hg0 (n : ℕ) : 0 ≤ g n := by dsimp [g]; positivity
  calc
    _ ≤ ∏ p ∈ P, Real.exp (c * g p) := by
      apply Finset.prod_le_prod₀ (fun p hp => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
      intro p hp
      have hlocal := primeLocalAbsoluteSum_pseries_bound h p (hP p hp) s σ hσ.le hs
      have hexp := Real.add_one_le_exp (c*g p)
      have heq : 1 + c*g p = 1 + (2:ℝ)^(m+1) / (p:ℝ)^(1+σ) := by dsimp [c,g]; ring
      change primeLocalAbsoluteSum h p s ≤ _
      rw [← heq] at hlocal
      exact hlocal.trans (by linarith [hexp])
    _ = Real.exp (∑ p ∈ P, c*g p) := by rw [Real.exp_sum]
    _ ≤ Real.exp (c * ∑' n : ℕ, g n) := by
      apply Real.exp_le_exp.mpr
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Summable.sum_le_tsum P (fun n hn => hg0 n) hg) hc

#print axioms primeLocalAbsoluteProduct_bound
#print axioms primeLocalAbsoluteSum_pseries_bound
#print axioms primeLocalAbsoluteSum_bound
#print axioms prime_subset_frequency_bound
end PrimeShifts
