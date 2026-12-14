module
public import Goldbach.IntegerTupleProduct
public import CorrelationAbsoluteLocal
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- Norm-sum of the actual single-prime density contributions. -/
noncomputable def integerLocalAbsoluteSum {m : ℕ} (h : Fin m → ℤ) (p : ℕ)
    (s : Fin m → ℂ) : ℝ :=
  ∑ B ∈ (Finset.univ : Finset (Fin m)).powerset,
    ‖(-1 : ℂ)^B.card * ((p:ℝ):ℂ)^(-(∑ i ∈ B, s i)) *
      (integerTupleDensity h (primeDivisorTuple p B) : ℂ)‖

/-- Each nonempty local choice is bounded by the common p^(-σ)/p
envelope, independently of the shifts and residue collisions. -/
theorem integerLocalAbsoluteSum_bound {m : ℕ} (h : Fin m → ℤ) (p : ℕ) (hp : p.Prime)
    (s : Fin m → ℂ) (σ : ℝ) (hσ : 0 ≤ σ) (hs : ∀ i, σ ≤ (s i).re) :
    integerLocalAbsoluteSum h p s ≤ 1 + (2:ℝ)^m * ((p:ℝ)^(-σ) / (p:ℝ)) := by
  classical
  let U := (Finset.univ : Finset (Fin m)).powerset
  let E := U.erase ∅
  let f := fun B : Finset (Fin m) =>
    ‖(-1 : ℂ)^B.card * ((p:ℝ):ℂ)^(-(∑ i ∈ B, s i)) *
      (integerTupleDensity h (primeDivisorTuple p B) : ℂ)‖
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpden : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hpow : 0 ≤ (p:ℝ)^(-σ) := Real.rpow_nonneg (by positivity) _
  have hempty : f ∅ = 1 := by simp [f, integerTupleDensity_empty]
  have hterm (B : Finset (Fin m)) (hB : B ≠ ∅) :
      f B ≤ (p:ℝ)^(-σ) / (p:ℝ) := by
    have hnon : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB
    have hw := prime_subset_frequency_bound p hp s σ hσ hs B hnon
    have hd := integer_tuple_density_prime h p hp B hnon
    by_cases hallow : B ∈ shiftSubsetFamily (fun i => h i % (p:ℤ))
    · simp only [hallow, ↓reduceIte] at hd
      dsimp only [f]
      rw [hd]
      push_cast
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        norm_div, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right hw (by positivity) |>.trans_eq (by ring)
    · simp only [hallow, ↓reduceIte] at hd
      simp [f, hd, div_nonneg hpow hpden.le]
  have hcard : (E.card : ℝ) ≤ (2:ℝ)^m := by
    have hh : E.card ≤ U.card := by simpa [E] using (Finset.card_erase_le (s := U) (a := ∅))
    have hU : U.card = 2^m := by simp [U]
    have ht : E.card ≤ 2^m := hh.trans_eq hU
    exact_mod_cast ht
  have hsum : (∑ B ∈ E, f B) ≤ (2:ℝ)^m * ((p:ℝ)^(-σ) / (p:ℝ)) := by
    calc
      _ ≤ ∑ _B ∈ E, ((p:ℝ)^(-σ) / (p:ℝ)) := by
        apply Finset.sum_le_sum
        intro B hB
        exact hterm B (Finset.mem_erase.mp hB).1
      _ = (E.card : ℝ) * ((p:ℝ)^(-σ) / (p:ℝ)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (div_nonneg hpow hpden.le)
  have hsplit := Finset.sum_erase_add (s := U) (f := f) (a := ∅) (by simp [U])
  change (∑ B ∈ E, f B) + f ∅ = (∑ B ∈ U, f B) at hsplit
  change (∑ B ∈ U, f B) ≤ _
  rw [← hsplit, hempty]
  linarith

/-- A summable p-series envelope for the local absolute sum. -/
theorem integerLocalAbsoluteSum_pseries_bound {m : ℕ} (h : Fin m → ℤ) (p : ℕ)
    (hp : p.Prime) (s : Fin m → ℂ) (σ : ℝ) (hσ : 0 ≤ σ)
    (hs : ∀ i, σ ≤ (s i).re) :
    integerLocalAbsoluteSum h p s ≤ 1 + (2:ℝ)^(m+1) / (p:ℝ)^(1+σ) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have hpden : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hpow : 0 ≤ (p:ℝ)^(-σ) := Real.rpow_nonneg hp0.le _
  have hinv : 1 / (p:ℝ) ≤ 2 / p := by
    apply (div_le_div_iff₀ hpden hp0).2
    linarith
  have hgain : (p:ℝ)^(-σ) / (p:ℝ) ≤ 2 / (p:ℝ)^(1+σ) := by
    calc
      _ ≤ (p:ℝ)^(-σ) * (2/p) := by
        simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_left hinv hpow
      _ = 2 / (p:ℝ)^(1+σ) := by
        rw [Real.rpow_add hp0, Real.rpow_one, Real.rpow_neg hp0.le]
        ring
  have hh := integerLocalAbsoluteSum_bound h p hp s σ hσ hs
  calc
    _ ≤ 1 + (2:ℝ)^m * ((p:ℝ)^(-σ) / (p:ℝ)) := hh
    _ ≤ 1 + (2:ℝ)^m * (2 / (p:ℝ)^(1+σ)) := by gcongr
    _ = _ := by rw [pow_succ]; ring

/-- A prime-cutoff-independent absolute product bound. -/
theorem integerLocalAbsoluteProduct_bound {m : ℕ} (h : Fin m → ℤ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (s : Fin m → ℂ)
    (σ : ℝ) (hσ : 0 < σ) (hs : ∀ i, σ ≤ (s i).re) :
    (∏ p ∈ P, integerLocalAbsoluteSum h p s) ≤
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
      have hlocal := integerLocalAbsoluteSum_pseries_bound h p (hP p hp) s σ hσ.le hs
      have hexp := Real.add_one_le_exp (c*g p)
      have heq : 1 + c*g p = 1 + (2:ℝ)^(m+1) / (p:ℝ)^(1+σ) := by dsimp [c,g]; ring
      change integerLocalAbsoluteSum h p s ≤ _
      rw [← heq] at hlocal
      exact hlocal.trans (by linarith [hexp])
    _ = Real.exp (∑ p ∈ P, c*g p) := by rw [Real.exp_sum]
    _ ≤ Real.exp (c * ∑' n : ℕ, g n) := by
      apply Real.exp_le_exp.mpr
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Summable.sum_le_tsum P (fun n hn => hg0 n) hg) hc


#print axioms integerLocalAbsoluteSum_bound
#print axioms integerLocalAbsoluteProduct_bound
end GoldbachEvenClasses
