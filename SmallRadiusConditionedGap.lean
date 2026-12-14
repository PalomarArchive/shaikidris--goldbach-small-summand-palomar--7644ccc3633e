module
public import SmallRadiusConditionedCancellation
public import MomentMixedMajorant
public import MomentConditionedMixedUnweighted
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- A conditioned mixed-moment limit and second-moment lower bound imply
an actual positive prime-hit gap, with all distribution assumptions carried
by the supplied limit and lower bound. -/
theorem conditioned_prime_hit_positive_gap
    (M : ℕ) (w χ G : ℝ → ℝ) (ρ C : ℝ) (J : ℝ → Finset ℤ)
    (N : ℝ → ℕ) (P : ℝ → Finset ℕ) (Y : ℝ → ℝ) (b : ℝ → ℕ)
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
    (hdata : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ N L ∧ 0 < Y L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ d : ℕ, N L < d → G (Real.log d / L) = 0) ∧
      (∀ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L), 1 ≤ n) ∧
      (∀ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
        ∀ a ∈ J L, (n:ℤ)+a = (target L a n:ℤ) ∧ N L < target L a n) ∧
      (J L).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C)
    (hmixed : Tendsto (fun L : ℝ =>
      (∑ a ∈ J L, (∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
        Real.log n * ((fullPrimeMarker (target L a n) L G)^2 *
          (simplexDeletedWeight (N L) n M w χ L (J L) a)^2)) /
          (Y L/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))) -
      ∑ j ∈ range (M+1), (j+1:ℝ)*(((J L).card.choose (j+1):ℕ):ℝ)*
        (((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)^(j+1)*
        markedSquareCoefficient M j w χ G) atTop (𝓝 0))
    (hsecond : ∀ᶠ L : ℝ in atTop,
      conditionedClassMass M (J L) L Λ / 2 - 1/16 ≤
      (∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
        Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) /
          (Y L/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))) :
    ∀ᶠ L : ℝ in atTop, (1/8:ℝ) ≤
      (∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
        Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) /
          (Y L/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) -
      (∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
        Real.log n * (((((J L).filter (fun a => (target L a n).Prime)).card:ℕ):ℝ)) *
          (fullSimplexDivisorWeight n M w χ L (J L))^2) /
          (Y L/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) := by
  classical
  have herr := (Metric.tendsto_nhds.mp hmixed) (1/16:ℝ) (by norm_num)
  filter_upwards [hdata,hsecond,herr] with L hd hsecondL herrL
  rcases hd with ⟨hL,hN,hY,hNexp,hGsupport,hsource,htarget,hsize⟩
  have hW : 0 < primorial (smallRadiusCutoff L) := primorial_pos _
  have hφ : 0 < (Nat.totient (primorial (smallRadiusCutoff L)):ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hW
  have hnorm : 0 < Y L / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ) := div_pos hY hφ
  have hineq := full_hit_count_moment_le_marker_moments (N := N L) (M := M)
    ((P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L)) (J L)
    (fun n a => target L a n) w χ L ρ (Y L / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) G
    hN hL hnorm hNexp hcut hG0 hGsupport hsource
    (fun n hn a ha => (htarget n hn a ha).1) (fun n hn a ha => (htarget n hn a ha).2)
  conv at hineq => rhs; rw [Finset.sum_div]
  have hcancel := conditioned_marked_main_cancellation M hM g χ G Λ B ρ hΛ hB hg hgs hgc
    hgzero hχ hχbound hcut hmass hsquare hlip (J L) L C hL hC hsize hbudget
  rw [← hw] at hcancel
  have heq : (∑ j ∈ range (M+1), (j+1:ℝ)*(((J L).card.choose (j+1):ℕ):ℝ)*
        (((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)^(j+1)*
        markedSquareCoefficient M j w χ G) =
      ∑ j ∈ range (M+1), (j+1:ℝ)*markedSquareCoefficient M j w χ G *
        (((J L).card.choose (j+1):ℕ):ℝ)*
        (((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)^(j+1) := by
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [heq] at herrL
  have herr' := (abs_lt.mp (by simpa [Real.dist_eq] using herrL)).2
  have hmass1 := conditioned_class_mass_ge_one M (J L) L Λ hL hΛ
  have hmass0 : 0 ≤ conditionedClassMass M (J L) L Λ := by linarith
  have hc := mul_le_mul_of_nonneg_right hcoefficient hmass0
  linarith

#print axioms conditioned_prime_hit_positive_gap
end PrimeShifts
