module
public import Goldbach.IntegerAbsoluteGlobal
public import CorrelationPrimeZetaBound
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter PrimeShifts
open scoped Topology

theorem integerLocalAbsoluteProduct_polynomial (m : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧
      ∀ (σ : ℝ), 0 < σ → σ < r → ∀ (h : Fin m → ℤ)
      (P : Finset ℕ) (_hP : ∀ p ∈ P, p.Prime) (s : Fin m → ℂ),
      (∀ i, σ ≤ (s i).re) →
      (∏ p ∈ P, integerLocalAbsoluteSum h p s) ≤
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
      change integerLocalAbsoluteSum h p s ≤ _
      have hlocal := integerLocalAbsoluteSum_pseries_bound h p (hP p hp) s σ hσ.le hs
      have hexp := Real.add_one_le_exp (c * (1/(p:ℝ)^(1+σ)))
      change integerLocalAbsoluteSum h p s ≤ Real.exp ((2:ℝ)^(m+1) * (1/(p:ℝ)^(1+σ)))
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


/-- Uniform polynomial absolute bound for the full divisor-density series,
with exponent depending only on the number of coordinates. -/
theorem integerDivisorFourierTerm_absolute_polynomial (m : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧
      ∀ (σ : ℝ), 0 < σ → σ < r → ∀ (h : Fin m → ℤ) (s : Fin m → ℂ),
      (∀ i, σ ≤ (s i).re) →
      (∑' d : Fin m → ℕ, ‖integerDivisorFourierTerm h s d‖) ≤
        (C/σ)^(2^(m+1) : ℕ) := by
  classical
  obtain ⟨r, C, hr, hC, hprod⟩ := integerLocalAbsoluteProduct_polynomial m
  refine ⟨r, C, hr, hC, ?_⟩
  intro σ hσ hσr h s hs
  apply Real.tsum_le_of_sum_le (fun _ => norm_nonneg _)
  intro T
  let P : Finset ℕ := T.biUnion (fun d => Finset.univ.biUnion (fun i => (d i).primeFactors))
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := by
    obtain ⟨d, hdT, hpd⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hpd
    exact (Nat.mem_primeFactors.mp hpi).1
  let T' := T.filter (fun d => ∀ i, Squarefree (d i))
  have hsub : T' ⊆ primeSupportedTuples (m := m) P := by
    intro d hd
    have hd' := Finset.mem_filter.mp hd
    apply (mem_primeSupportedTuples_iff P hP d).mpr
    intro i
    refine ⟨hd'.2 i, ?_⟩
    intro p hp
    exact Finset.mem_biUnion.mpr ⟨d, hd'.1,
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩⟩
  have hsum : (∑ d ∈ T, ‖integerDivisorFourierTerm h s d‖) =
      ∑ d ∈ T', ‖integerDivisorFourierTerm h s d‖ := by
    dsimp [T']
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases hd' : ∀ i, Squarefree (d i)
    · simp [hd']
    · simp [hd', integerDivisorFourierTerm_eq_zero_of_not_squarefree h s d hd']
  rw [hsum]
  calc
    _ ≤ ∑ d ∈ primeSupportedTuples (m := m) P, ‖integerDivisorFourierTerm h s d‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
    _ = ∏ p : {p // p ∈ P}, integerLocalAbsoluteSum h p.1 s :=
      integerFiniteDivisorAbsoluteSum_eq_product h P hP s
    _ = ∏ p ∈ P, integerLocalAbsoluteSum h p s :=
      Finset.prod_coe_sort P (fun p : ℕ => integerLocalAbsoluteSum h p s)
    _ ≤ _ := hprod σ hσ hσr h P hP s hs

/-- On the paper's Fourier line, the full absolute divisor series is bounded
by a fixed power of L, uniformly over all shifts and all frequencies. -/
theorem integerDivisorFourierTerm_absolute_fourierLine (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h : Fin m → ℤ) (y : Fin m → ℝ),
      (∑' d : Fin m → ℕ, ‖integerDivisorFourierTerm h
        (fun i => (1 + Complex.I * (y i : ℂ)) / (L : ℂ)) d‖) ≤
        (C*L)^(2^(m+1) : ℕ) := by
  obtain ⟨r, C, hr, hC, hbound⟩ := integerDivisorFourierTerm_absolute_polynomial m
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_gt_atTop (max 1 (1/r))] with L hL
  have hL1 : 1 < L := lt_of_le_of_lt (le_max_left _ _) hL
  have hLr : 1/r < L := lt_of_le_of_lt (le_max_right _ _) hL
  have hL0 : 0 < L := by linarith
  have hσ : 0 < (1:ℝ)/L := one_div_pos.mpr hL0
  have hσr : (1:ℝ)/L < r := (div_lt_iff₀ hL0).2 (by
    have hh := (div_lt_iff₀ hr).1 hLr
    nlinarith)
  intro h y
  let s : Fin m → ℂ := fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)
  have hs (i : Fin m) : (1:ℝ)/L ≤ (s i).re := by
    dsimp [s]
    rw [Complex.div_ofReal_re]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
    exact le_rfl
  have hb := hbound (1/L) hσ hσr h s hs
  have heq : C/(1/L) = C*L := by field_simp
  rw [heq] at hb
  exact hb


#print axioms integerDivisorFourierTerm_absolute_fourierLine
#print axioms integerLocalAbsoluteProduct_polynomial
end GoldbachEvenClasses
