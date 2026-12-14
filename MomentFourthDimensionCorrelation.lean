module
public import MomentFourthDimensionMain
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped ContDiff SchwartzMap Topology

/-- The actual normalized four-block correlation at fixed dimensions. -/
noncomputable def fourDimensionCorrelation (M j k l m : ℕ) (w χ : ℝ → ℝ)
    (L : ℝ) (N : ℕ) (P : Finset ℕ) (Y : ℝ)
    (p : (Finset ℤ × Finset ℤ) × (Finset ℤ × Finset ℤ)) : ℝ :=
  divisorCorrelation P (boundedCorrelationTuples ((j+k)+(l+m)) N) (fourDimensionShift j k l m p)
    (correlationPairTest
      (correlationPairTest (truncatedCumulativeSimplexTest M w χ L j) (truncatedCumulativeSimplexTest M w χ L k))
      (correlationPairTest (truncatedCumulativeSimplexTest M w χ L l) (truncatedCumulativeSimplexTest M w χ L m))) / Y

/-- At fixed block dimensions, the actual sum of four-block correlations is
bounded by a uniform main term and explicit weighted progression and Fourier
errors. -/
theorem four_dimension_correlation_uniform_bound
    (M j k l m : ℕ) (w χ : ℝ → ℝ) (ρ A C₀ : ℝ) (hρ : 0 < ρ) (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0) :
    ∃ H B C : ℝ, ∃ b : ℕ, 0 ≤ H ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ᶠ L : ℝ in atTop, ∀ (J : Finset ℤ) (D : ℤ) (K N : ℕ)
      (P : Finset ℕ) (Y : ℝ) (E : ℕ → ℝ),
      (∀ a ∈ J, a ≠ 0) → 1 ≤ D → (∀ a ∈ J, |a| ≤ D) → (D:ℝ) ≤ Real.exp L →
      3 ≤ K → 1 ≤ Real.log K → Real.log (2*(D:ℝ)) ≤ A*K →
      (J.card:ℝ) * ((∏ p ∈ primeCutoff K, (p:ℝ)/((p:ℝ)-1))/L) ≤ C₀ →
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ N → 0 < Y → (∀ q, 0 ≤ E q) →
      (∀ p ∈ P, p.Prime ∧ N < p) →
      (∀ q ∈ squarefreeCorrelationModuli N, ∀ a < q, a.Coprime q →
        |logPrimeResidue P q a - Y / q.totient| ≤ E q) →
      |∑ p ∈ fourDimensionFamily J j k l m, fourDimensionCorrelation M j k l m w χ L N P Y p| ≤
        H + (J.card:ℝ)^((j+k)+(l+m)) *
          (B * (∑ q ∈ squarefreeCorrelationModuli N,
            ((2^((j+k)+(l+m)))^q.primeFactors.card : ℕ) * E q) / Y) +
        (C*(Real.log L)^b / Real.sqrt L) *
          ∑ t ∈ Finset.range (((j+k)+(l+m))+1), ((16*J.card:ℝ)/L)^t := by
  classical
  obtain ⟨W,C,B,b,hC,hB,hcorr⟩ := four_simplex_correlation_uniform_coefficients M j k l m w χ ρ hρ hw hwcompact hχ hcut
  obtain ⟨H,hH,hmain⟩ := four_dimension_fourier_main_uniform_bound j k l m W A C₀ hA hC₀
  refine ⟨H,B,C,b,hH,hB,hC,?_⟩
  filter_upwards [hcorr,eventually_ge_atTop (1:ℝ)] with L hc hL
  intro J D K N P Y E hnz hD hsh hDexp hK hlog hscale hsize hN hY hE hP hAP
  let Q := fourDimensionFamily J j k l m
  let h := fourDimensionShift j k l m
  let T : ℝ := B * (∑ q ∈ squarefreeCorrelationModuli N,
    ((2^((j+k)+(l+m)))^q.primeFactors.card : ℕ) * E q) / Y
  let R : ℝ := C*(Real.log L)^b / Real.sqrt L
  let e : ((Finset ℤ × Finset ℤ) × (Finset ℤ × Finset ℤ)) → ℝ := fun p =>
    fourDimensionCorrelation M j k l m w χ L N P Y p - (fourierCorrelationMain W (h p) L).re
  have hLpos : 0 < L := by linarith
  have hT : 0 ≤ T := by
    dsimp [T]
    apply div_nonneg (mul_nonneg hB ?_) hY.le
    apply Finset.sum_nonneg
    intro q hq
    exact mul_nonneg (by positivity) (hE q)
  have hR : 0 ≤ R := by
    have hlogL := Real.log_nonneg hL
    dsimp [R]
    positivity
  have hpoint : ∀ p ∈ Q, |e p| ≤ T + R * L^(-((fourSubsetUnion p).card : ℤ)) := by
    intro p hp
    have ⟨hpJ,_,_,_,_⟩ := four_dimension_family_facts J j k l m p hp
    have ⟨hv,_⟩ := four_dimension_family_shift_union J j k l m p hp
    have ⟨hl,hr⟩ := Finset.mem_product.mp hpJ
    have ⟨ha,hb⟩ := Finset.mem_product.mp hl
    have ⟨hc',hd⟩ := Finset.mem_product.mp hr
    have hu : fourSubsetUnion p ⊆ J :=
      Finset.union_subset (Finset.union_subset (Finset.mem_powerset.mp ha) (Finset.mem_powerset.mp hb))
        (Finset.union_subset (Finset.mem_powerset.mp hc') (Finset.mem_powerset.mp hd))
    have hmem (i : Fin ((j+k)+(l+m))) : h p i ∈ J := by
      apply hu
      rw [← hv]
      simp only [shiftValues, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨i,rfl⟩
    have hh := hc (h p) D N P Y E hD hDexp (fun i => hnz _ (hmem i))
      (fun i => hsh _ (hmem i)) hN hY hE hP hAP
    dsimp only at hh
    change |e p| ≤ _
    have hnorm : ‖(L:ℂ)^(-((shiftValues (h p)).card:ℤ))‖ =
        L^(-((fourSubsetUnion p).card:ℤ)) := by
      rw [hv, norm_zpow]
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hLpos.le]
    rw [hnorm] at hh
    dsimp [e,fourDimensionCorrelation,fourierCorrelationMain,T,R]
    convert hh using 1 <;> ring
  have herr := four_dimension_total_error_bound J j k l m L T R hLpos hT hR e hpoint
  have hm := hmain J D K L hnz hD hsh hK hlog hscale hLpos hsize
  have hmre : |∑ p ∈ Q, (fourierCorrelationMain W (h p) L).re| ≤ H := by
    have hh := Complex.abs_re_le_norm (∑ p ∈ Q, fourierCorrelationMain W (h p) L)
    simp only [Complex.re_sum] at hh
    exact hh.trans hm
  have hidentity : (∑ p ∈ Q, fourDimensionCorrelation M j k l m w χ L N P Y p) =
      (∑ p ∈ Q, e p) + (∑ p ∈ Q, (fourierCorrelationMain W (h p) L).re) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    dsimp [e]
    ring
  rw [hidentity]
  have htriangle := abs_add_le (∑ p ∈ Q, e p) (∑ p ∈ Q, (fourierCorrelationMain W (h p) L).re)
  dsimp [T,R] at herr ⊢
  linarith

#print axioms four_dimension_correlation_uniform_bound
end PrimeShifts
