module
public import CorrelationAbsoluteGlobal
public import CorrelationPrimeZetaBound
@[expose] public section

namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- Uniform polynomial absolute bound for the full divisor-density series,
with exponent depending only on the number of coordinates. -/
theorem divisorFourierTerm_absolute_polynomial (m : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧
      ∀ (σ : ℝ), 0 < σ → σ < r → ∀ (h : Fin m → ℤ) (s : Fin m → ℂ),
      (∀ i, σ ≤ (s i).re) →
      (∑' d : Fin m → ℕ, ‖divisorFourierTerm h s d‖) ≤
        (C/σ)^(2^(m+1) : ℕ) := by
  classical
  obtain ⟨r, C, hr, hC, hprod⟩ := primeLocalAbsoluteProduct_polynomial m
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
  have hsum : (∑ d ∈ T, ‖divisorFourierTerm h s d‖) =
      ∑ d ∈ T', ‖divisorFourierTerm h s d‖ := by
    dsimp [T']
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases hd' : ∀ i, Squarefree (d i)
    · simp [hd']
    · simp [hd', divisorFourierTerm_eq_zero_of_not_squarefree h s d hd']
  rw [hsum]
  calc
    _ ≤ ∑ d ∈ primeSupportedTuples (m := m) P, ‖divisorFourierTerm h s d‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
    _ = ∏ p : {p // p ∈ P}, primeLocalAbsoluteSum h p.1 s :=
      finiteDivisorAbsoluteSum_eq_product h P hP s
    _ = ∏ p ∈ P, primeLocalAbsoluteSum h p s :=
      Finset.prod_coe_sort P (fun p : ℕ => primeLocalAbsoluteSum h p s)
    _ ≤ _ := hprod σ hσ hσr h P hP s hs

/-- On the paper's Fourier line, the full absolute divisor series is bounded
by a fixed power of L, uniformly over all shifts and all frequencies. -/
theorem divisorFourierTerm_absolute_fourierLine (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h : Fin m → ℤ) (y : Fin m → ℝ),
      (∑' d : Fin m → ℕ, ‖divisorFourierTerm h
        (fun i => (1 + Complex.I * (y i : ℂ)) / (L : ℂ)) d‖) ≤
        (C*L)^(2^(m+1) : ℕ) := by
  obtain ⟨r, C, hr, hC, hbound⟩ := divisorFourierTerm_absolute_polynomial m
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

#print axioms divisorFourierTerm_absolute_fourierLine
#print axioms divisorFourierTerm_absolute_polynomial
end PrimeShifts
