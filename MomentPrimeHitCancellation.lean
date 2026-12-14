module
public import MomentMarkedPrimeHit
public import MomentMarkedAggregate
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

theorem prime_hit_moment_cancellation_upper_eventually
    (M : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (C₀ Ksize A₀ : ℝ) (hC₀ : 0 ≤ C₀) (hKsize : 0 ≤ Ksize) (hA₀ : 0 ≤ A₀)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ)
    (Y A z : ℝ → ℝ) (E : ℝ → ℕ → ℝ) (R : ℕ) (target : ℝ → ℤ → ℕ → ℕ)
    (K : ℝ → ℕ) (hK : Tendsto K atTop atTop)
    (hbase : ∀ᶠ L : ℝ in atTop, 0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ d : ℕ, N L < d → G (Real.log d / L) = 0) ∧
      (∀ a ∈ J L, (∀ n ∈ P L, (n:ℤ)+a = (target L a n:ℤ)) ∧
        (∀ n ∈ P L, target L a n ≠ 0)))
    (hsize : ∀ᶠ L : ℝ in atTop, ((J L).card : ℝ) ≤ Ksize*L)
    (hoff : ∀ j ≤ M, ∀ k ≤ M, markedTotalOffConditions j k ρ C₀ J D N P Y A z E R)
    (hdiag : ∀ j ≤ M, markedTotalDiagConditions j ρ C₀ J D N P Y A z E R)
    (haverage : ∀ j ≤ M, ∃ B : ℝ, ∀ᶠ L : ℝ in atTop, ∃ D' : ℤ,
      (∀ a ∈ J L, a ≠ 0) ∧ 1 ≤ D' ∧ (∀ a ∈ J L, |a| ≤ D') ∧
      3 ≤ K L ∧ Real.log (2*(D':ℝ)) ≤ A₀*(K L) ∧ 0 < L ∧
      momentClassCoefficient (J L) (K L) (j+1) L ≤ B)
    (hG0 : G 0 = 1)
    (hgeometry : ∀ᶠ L : ℝ in atTop, 1 ≤ N L ∧ 0 < Y L ∧
      (∀ n ∈ P L, 1 ≤ n) ∧ (∀ n ∈ P L, ∀ a ∈ J L, N L < target L a n))
    (hM : 0 < M) (g : ℝ → ℝ) (Λ B C : ℝ)
    (hΛ : 0 < Λ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hbudget : 4*C ≤ Λ)
    (hg : ∀ u, 0 ≤ g u) (hgs : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgzero : ∀ u, u < 0 → g u = 0)
    (hχbound : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hmass : ∫ u, g u = Real.sqrt Λ) (hsquare : ∫ u, (g u)^2 = 1)
    (hlip : ∀ s t, |χ s - χ t| ≤ B * |s-t|)
    (hwformula : w = fun u => (M:ℝ) / Real.sqrt Λ * g ((M:ℝ)*u))
    (hclasssize : ∀ᶠ L : ℝ in atTop, 0 < L ∧ (J L).card *
      ((∏ p ∈ primeCutoff (K L), (p:ℝ) / ((p:ℝ)-1)) / L) ≤ C) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      (∑ n ∈ P L, Real.log n *
        ((((J L).filter (fun a => (target L a n).Prime)).card:ℕ):ℝ) *
          (fullSimplexDivisorWeight n M w χ L (J L))^2) / Y L ≤
      (∫ x : ℝ in Set.Ioi 0, (deriv G x)^2) *
        (C * ((((B / ((M:ℝ)*Real.sqrt Λ)) * ∫ u, |u| * g u)^2) + (1/2:ℝ)^(M/2)) *
          (∑ j ∈ range (M+1), momentClassCoefficient (J L) (K L) j L * ((M:ℝ)/Λ)^j)) + ε := by
  intro ε hε
  have hprime := prime_hit_moment_class_upper_eventually M w χ G ρ r hρ hr hw hwcompact
    hχ hcut hvanish hG hGc hGs C₀ Ksize A₀ hC₀ hKsize hA₀ J D N P Y A z E R target K
    hK hbase hsize hoff hdiag haverage hG0 hgeometry ε hε
  filter_upwards [hprime,hclasssize] with L hprimeL hclassL
  have hc := marked_class_main_cancellation_bound M hM g χ G Λ B ρ hΛ hB hg hgs hgc
    hgzero hχ hχbound hcut hmass hsquare hlip (J L) (K L) L C hclassL.1 hC hclassL.2 hbudget
  rw [← hwformula] at hc
  linarith

#print axioms prime_hit_moment_cancellation_upper_eventually
end PrimeShifts
