module
public import SmallRadiusConditionedGap
public import SmallRadiusUniformClasses
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- A common mixed-moment asymptotic and second-moment lower bound yield
one eventual positive prime-hit gap for every selected residue class. -/
theorem conditioned_uniform_prime_hit_positive_gap
    (M : ℕ) (w χ G : ℝ → ℝ) (ρ C : ℝ) (J : ℝ → ℕ → Finset ℤ) (classes : ℝ → Finset ℕ)
    (N : ℝ → ℕ) (P : ℝ → Finset ℕ) (Y : ℝ → ℝ)
    (target : ℝ → ℤ → ℕ → ℕ) (g : ℝ → ℝ) (Λ B : ℝ)
    (hM : 0 < M) (hΛ : 0 < Λ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hbudget : 4*C ≤ Λ)
    (hg : ∀ u, 0 ≤ g u) (hgs : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgzero : ∀ u, u < 0 → g u = 0)
    (hχ : ContDiff ℝ ∞ χ) (hχbound : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hmass : ∫ u, g u = Real.sqrt Λ) (hsquare : ∫ u, (g u)^2 = 1)
    (hlip : ∀ s t, |χ s - χ t| ≤ B * |s-t|)
    (hw : w = fun u => (M:ℝ)/Real.sqrt Λ*g ((M:ℝ)*u)) (hG0 : G 0 = 1)
    (hcoefficient : (∫ x : ℝ in Ioi 0, (deriv G x)^2) *
      (C * (((B / ((M:ℝ)*Real.sqrt Λ)) * ∫ u, |u| * g u)^2 + (1/2:ℝ)^(M/2))) ≤ 1/4)
    (hne : ∀ᶠ L : ℝ in atTop, (classes L).Nonempty)
    (hdata : ∀ᶠ L : ℝ in atTop, ∀ c ∈ classes L,
      0 < L ∧ 1 ≤ N L ∧ 0 < Y L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ d : ℕ, N L < d → G (Real.log d / L) = 0) ∧
      (∀ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = c), 1 ≤ n) ∧
      (∀ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = c),
        ∀ a ∈ J L c, (n:ℤ)+a = (target L a n:ℤ) ∧ N L < target L a n) ∧
      (J L c).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C)
    (hmixed : ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ c ∈ classes L,
      |(∑ a ∈ J L c, (∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = c),
        Real.log n * ((fullPrimeMarker (target L a n) L G)^2 *
          (simplexDeletedWeight (N L) n M w χ L (J L c) a)^2)) /
          (Y L/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))) -
      ∑ j ∈ range (M+1), (j+1:ℝ)*(((J L c).card.choose (j+1):ℕ):ℝ)*
        (((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)^(j+1)*
        markedSquareCoefficient M j w χ G| < ε)
    (hsecond : ∀ᶠ L : ℝ in atTop, ∀ c ∈ classes L,
      conditionedClassMass M (J L c) L Λ / 2 - 1/16 ≤
      (∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = c),
        Real.log n * (fullSimplexDivisorWeight n M w χ L (J L c))^2) /
          (Y L/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))) :
    ∀ᶠ L : ℝ in atTop, ∀ c ∈ classes L, (1/8:ℝ) ≤
      (∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = c),
        Real.log n * (fullSimplexDivisorWeight n M w χ L (J L c))^2) /
          (Y L/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) -
      (∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = c),
        Real.log n * (((((J L c).filter (fun a => (target L a n).Prime)).card:ℕ):ℝ)) *
          (fullSimplexDivisorWeight n M w χ L (J L c))^2) /
          (Y L/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) := by
  classical
  let Pgap : ℝ → ℕ → Prop := fun L c => (1/8:ℝ) ≤
      (∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = c),
        Real.log n * (fullSimplexDivisorWeight n M w χ L (J L c))^2) /
          (Y L/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) -
      (∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = c),
        Real.log n * (((((J L c).filter (fun a => (target L a n).Prime)).card:ℕ):ℝ)) *
          (fullSimplexDivisorWeight n M w χ L (J L c))^2) /
          (Y L/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))
  let bad : ℝ → Prop := fun L => ∃ c ∈ classes L, ¬ Pgap L c
  let pick : ℝ → ℕ := fun L =>
    if h : bad L then Classical.choose h
    else if h : (classes L).Nonempty then Classical.choose h else 0
  have hpick : ∀ᶠ L : ℝ in atTop, pick L ∈ classes L := by
    filter_upwards [hne] with L hL
    dsimp [pick]
    split
    · next h => exact (Classical.choose_spec h).1
    · exact Classical.choose_spec hL
  have hd : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ N L ∧ 0 < Y L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ d : ℕ, N L < d → G (Real.log d / L) = 0) ∧
      (∀ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = pick L), 1 ≤ n) ∧
      (∀ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = pick L),
        ∀ a ∈ J L (pick L), (n:ℤ)+a = (target L a n:ℤ) ∧ N L < target L a n) ∧
      (J L (pick L)).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C := by
    filter_upwards [hdata,hpick] with L h hp
    exact h (pick L) hp
  have hs : ∀ᶠ L : ℝ in atTop,
      conditionedClassMass M (J L (pick L)) L Λ / 2 - 1/16 ≤
      (∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = pick L),
        Real.log n * (fullSimplexDivisorWeight n M w χ L (J L (pick L)))^2) /
          (Y L/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) := by
    filter_upwards [hsecond,hpick] with L h hp
    exact h (pick L) hp
  have hm : Tendsto (fun L : ℝ =>
      (∑ a ∈ J L (pick L), (∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = pick L),
        Real.log n * ((fullPrimeMarker (target L a n) L G)^2 *
          (simplexDeletedWeight (N L) n M w χ L (J L (pick L)) a)^2)) /
          (Y L/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))) -
      ∑ j ∈ range (M+1), (j+1:ℝ)*(((J L (pick L)).card.choose (j+1):ℕ):ℝ)*
        (((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)^(j+1)*
        markedSquareCoefficient M j w χ G) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hmixed ε hε,hpick] with L h hp
    simpa [Real.dist_eq] using h (pick L) hp
  have hgaps := conditioned_prime_hit_positive_gap M w χ G ρ C (fun L => J L (pick L)) N P Y pick
    target g Λ B hM hΛ hB hC hbudget hg hgs hgc hgzero hχ hχbound hcut hmass hsquare hlip hw hG0 hcoefficient hd hm hs
  filter_upwards [hgaps] with L hp
  intro c hc
  by_contra hnot
  have hbad : bad L := ⟨c,hc,hnot⟩
  have hn : ¬ Pgap L (pick L) := by
    dsimp [pick]
    rw [dif_pos hbad]
    exact (Classical.choose_spec hbad).2
  exact hn hp

#print axioms conditioned_uniform_prime_hit_positive_gap
end PrimeShifts
