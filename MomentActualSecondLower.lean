module
public import MomentOrthantLower
public import MomentClassBound
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

theorem actual_second_moment_orthant_lower_eventually
    (M : ℕ) (w χ : ℝ → ℝ) (ρ r C₀ A : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀) (hA : 0 ≤ A)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (J : ℝ → Finset ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ) (Y : ℝ → ℝ) (K : ℝ → ℕ)
    (hK : Tendsto K atTop atTop)
    (hbase : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ n ∈ P L, ∀ a ∈ J L, (n:ℤ)+a ≠ 0))
    (hinputs : ∀ j ≤ M, ∀ k ≤ M, ∀ᶠ L : ℝ in atTop,
      ∃ (D : ℤ) (A z : ℝ) (E : ℕ → ℝ) (R : ℕ),
        MomentEnvelopeInput j k ρ C₀ L (J L) D (N L) (P L) (Y L) A z E R)
    (haverage : ∀ j ≤ M, ∃ B : ℝ, ∀ᶠ L : ℝ in atTop, ∃ D : ℤ,
      (∀ a ∈ J L, a ≠ 0) ∧ 1 ≤ D ∧ (∀ a ∈ J L, |a| ≤ D) ∧
      3 ≤ K L ∧ Real.log (2*(D:ℝ)) ≤ A*(K L) ∧ 0 < L ∧
      momentClassCoefficient (J L) (K L) j L ≤ B) (hM : 0 < M) (g : ℝ → ℝ) (β Λ C : ℝ) (hβ : 0 < β) (hΛ : 0 < Λ)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgv : ∃ r : ℝ, 0 < r ∧ ∀ u, u < r → g u = 0)
    (hmass : ∫ u, g u = Real.sqrt Λ) (hsquare : ∫ u, (g u)^2 = 1)
    (hgmoment : (∫ u, u*(g u)^2) < β/2)
    (hc : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hone : ∀ x, |x| ≤ β → χ x = 1)
    (hwformula : w = fun u => (M:ℝ) / Real.sqrt Λ * g ((M:ℝ)*u))
    (hclasssize : ∀ᶠ L : ℝ in atTop, 0 < L ∧ (J L).card *
      ((∏ p ∈ primeCutoff (K L), (p:ℝ) / ((p:ℝ)-1)) / L) ≤ C) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      (∑ j ∈ range (M+1), momentClassCoefficient (J L) (K L) j L * ((M:ℝ)/Λ)^j) / 2 - ε ≤
      (∑ n ∈ P L, Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) / Y L := by
  intro ε hε
  have hm := normalized_second_moment_with_class_coefficients M w χ ρ r C₀ A
    hρ hr hC₀ hA hw hwcompact hχ hcut hvanish J N P Y K hK hbase hinputs haverage
  have herr := (Metric.tendsto_nhds.mp hm) ε hε
  filter_upwards [herr,hclasssize] with L herrL hclassL
  have hsum :
      (∑ j ∈ range (M+1), momentClassCoefficient (J L) (K L) j L * ((M:ℝ)/Λ)^j) / 2 ≤
      ∑ j ∈ range (M+1), momentClassCoefficient (J L) (K L) j L *
        (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
          (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ) := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro j hj
    have hjM : j ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hcoef := (moment_class_coefficient_size_bound (J L) (K L) j L C hclassL.1 hclassL.2).1
    have hbound := truncated_orthant_L2_lower j M g χ β ρ Λ hM hjM hβ hΛ hg hgc hgv
      hmass hsquare hgmoment hχ hc hone hcut
    rw [← hwformula] at hbound
    have ht := mul_le_mul_of_nonneg_left hbound hcoef
    linarith
  have herr' : |(∑ n ∈ P L, Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) / Y L -
      ∑ j ∈ range (M+1), momentClassCoefficient (J L) (K L) j L *
        (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
          (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ)| < ε := by
    simpa [Real.dist_eq] using herrL
  linarith [(abs_lt.mp herr').1]

#print axioms actual_second_moment_orthant_lower_eventually
end PrimeShifts
