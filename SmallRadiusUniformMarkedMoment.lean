module
public import MomentConditionedMixedUnweighted
public import SmallRadiusUniformClasses
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The conditioned mixed-moment asymptotic is uniform over all selected
classes, provided the stated common progression and geometry bounds hold. -/
theorem conditioned_marked_uniform_moment_of_unweighted_savings
    (M : ℕ) (w χ G : ℝ → ℝ) (ρ r C₀ : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (J : ℝ → ℕ → Finset ℤ) (C : ℝ → Finset ℕ) (D : ℝ → ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ) (Y : ℝ → ℕ)
    (target : ℝ → ℤ → ℕ → ℕ) (X K : ℝ → ℕ) (z : ℝ → ℝ) (budget : ℕ → ℕ)
    (hz : Tendsto z atTop atTop)
    (hne : ∀ᶠ L : ℝ in atTop, (C L).Nonempty)
    (hbase : ∀ᶠ L : ℝ in atTop, ∀ c ∈ C L, 0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ d : ℕ, N L < d → G (Real.log d / L) = 0) ∧
      (∀ a ∈ J L c, shiftGoodInClass (primorial (smallRadiusCutoff L)) (c) a ∧
        (∀ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = c),
          (n:ℤ)+a = (target L a n:ℤ)) ∧
        (∀ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = c),
          target L a n ≠ 0)))
    (hdata : ∀ᶠ L : ℝ in atTop, ∀ c ∈ C L, 0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧
      (∀ a ∈ J L c, a ≠ 0 ∧ |a| ≤ D L) ∧
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ (((N L)^4:ℕ):ℝ) ∧ 0 < (Y L:ℝ) ∧
      (∀ p ∈ P L, p.Prime ∧ (N L)^4 < p) ∧
      c < primorial (smallRadiusCutoff L) ∧ (c).Coprime (primorial (smallRadiusCutoff L)) ∧
      (J L c).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀)
    (hsaving : ∀ s ≤ (1+1)+(M+M), ∀ᶠ L : ℝ in atTop, ∀ c ∈ C L,
      let W := primorial (smallRadiusCutoff L)
      2 ≤ K L ∧ 1 ≤ Real.log (K L) ∧ 1 ≤ z L ∧
      Real.log (K L) ≤ z L ∧ Real.log (X L+Y L) ≤ z L ∧ K L ≤ Y L ∧
      (N L)^4*W ≤ K L ∧
      (∀ p ∈ P L, p.Prime ∧ X L ≤ p ∧ p ≤ X L+Y L) ∧
      (∑ q ∈ squarefreeCorrelationModuli (K L), maxReducedProgressionError (P L) (Y L) q) ≤
        (Y L:ℝ) / (z L)^(2*(budget s+1)+3+⌈((2:ℝ)^s)^2⌉₊) ∧
      ((J L c).card:ℝ)^s * (Nat.totient W:ℝ) ≤ (z L)^(budget s))  :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ c ∈ C L,
      |(∑ a ∈ J L c, (∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = c),
        Real.log n * ((fullPrimeMarker (target L a n) L G)^2 *
          (simplexDeletedWeight (N L) n M w χ L (J L c) a)^2)) /
          ((Y L:ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))) -
      ∑ j ∈ Finset.range (M+1),
        (j+1:ℝ)*(((J L c).card.choose (j+1):ℕ):ℝ)*
          (((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)^(j+1)*
          markedSquareCoefficient M j w χ G| < ε := by
  let f : ℝ → ℕ → ℝ := fun L c =>
          (∑ a ∈ J L c, (∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = c),
        Real.log n * ((fullPrimeMarker (target L a n) L G)^2 *
          (simplexDeletedWeight (N L) n M w χ L (J L c) a)^2)) /
          ((Y L:ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))) -
      ∑ j ∈ Finset.range (M+1),
        (j+1:ℝ)*(((J L c).card.choose (j+1):ℕ):ℝ)*
          (((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)^(j+1)*
          markedSquareCoefficient M j w χ G
  apply selector_tendsto_implies_uniform atTop C f hne
  intro b hb
  have hb₁ : ∀ᶠ L : ℝ in atTop, 0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ d : ℕ, N L < d → G (Real.log d / L) = 0) ∧
      (∀ a ∈ J L (b L), shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L) a ∧
        (∀ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
          (n:ℤ)+a = (target L a n:ℤ)) ∧
        (∀ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L), target L a n ≠ 0)) := by
    filter_upwards [hbase,hb] with L h hbL
    exact h (b L) hbL
  have hb₂ : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧
      (∀ a ∈ J L (b L), a ≠ 0 ∧ |a| ≤ D L) ∧
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ (((N L)^4:ℕ):ℝ) ∧ 0 < (Y L:ℝ) ∧
      (∀ p ∈ P L, p.Prime ∧ (N L)^4 < p) ∧
      b L < primorial (smallRadiusCutoff L) ∧ (b L).Coprime (primorial (smallRadiusCutoff L)) ∧
      (J L (b L)).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀ := by
    filter_upwards [hdata,hb] with L h hbL
    exact h (b L) hbL
  have hb₃ : ∀ s ≤ (1+1)+(M+M), ∀ᶠ L : ℝ in atTop,
      let W := primorial (smallRadiusCutoff L)
      2 ≤ K L ∧ 1 ≤ Real.log (K L) ∧ 1 ≤ z L ∧
      Real.log (K L) ≤ z L ∧ Real.log (X L+Y L) ≤ z L ∧ K L ≤ Y L ∧
      (N L)^4*W ≤ K L ∧
      (∀ p ∈ P L, p.Prime ∧ X L ≤ p ∧ p ≤ X L+Y L) ∧
      (∑ q ∈ squarefreeCorrelationModuli (K L), maxReducedProgressionError (P L) (Y L) q) ≤
        (Y L:ℝ) / (z L)^(2*(budget s+1)+3+⌈((2:ℝ)^s)^2⌉₊) ∧
      ((J L (b L)).card:ℝ)^s * (Nat.totient W:ℝ) ≤ (z L)^(budget s) := by
    intro s hs
    filter_upwards [hsaving s hs,hb] with L h hbL
    exact h (b L) hbL
  exact conditioned_marked_moment_of_unweighted_savings M w χ G ρ r C₀ hρ hr hC₀
    hw hwcompact hχ hcut hvanish hG hGc hGs (fun L => J L (b L)) D N P Y b target X K z budget hz hb₁ hb₂ hb₃

#print axioms conditioned_marked_uniform_moment_of_unweighted_savings
end PrimeShifts
