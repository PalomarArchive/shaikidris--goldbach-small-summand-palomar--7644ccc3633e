module
public import MomentConditionedMarkedAdmissible
public import MomentConditionedMixedActualLimit
public import MomentConditionedMixedDiagonalLimit
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The actual marked moment, under explicit uniform class and progression savings. -/
theorem conditioned_marked_moment_of_progression_savings
    (M : ℕ) (w χ G : ℝ → ℝ) (ρ r C₀ : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ) (Y : ℝ → ℝ) (b : ℝ → ℕ)
    (target : ℝ → ℤ → ℕ → ℕ)
    (hbase : ∀ᶠ L : ℝ in atTop, 0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ d : ℕ, N L < d → G (Real.log d / L) = 0) ∧
      (∀ a ∈ J L, shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L) a ∧
        (∀ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
          (n:ℤ)+a = (target L a n:ℤ)) ∧
        (∀ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
          target L a n ≠ 0)))
    (hdata : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧
      (∀ a ∈ J L, a ≠ 0 ∧ |a| ≤ D L) ∧
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ (((N L)^4:ℕ):ℝ) ∧ 0 < Y L ∧
      (∀ p ∈ P L, p.Prime ∧ (N L)^4 < p) ∧
      b L < primorial (smallRadiusCutoff L) ∧ (b L).Coprime (primorial (smallRadiusCutoff L)) ∧
      (J L).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀)
    (hoffProg : ∀ j ≤ M, ∀ k ≤ M, Tendsto (fun L : ℝ => ((J L).card:ℝ)^(j+k+1) *
      conditionedMarkedProgressionError ((1+1)+(j+k)) ((N L)^4) (P L) (Y L) L) atTop (𝓝 0))
    (hdiagProg : ∀ j ≤ M, Tendsto (fun L : ℝ => ((J L).card:ℝ)^(j+1) *
      conditionedMarkedProgressionError ((1+1)+(j+j)) ((N L)^4) (P L) (Y L) L) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ =>
      (∑ a ∈ J L, (∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
        Real.log n * ((fullPrimeMarker (target L a n) L G)^2 *
          (simplexDeletedWeight (N L) n M w χ L (J L) a)^2)) /
          (Y L/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))) -
      ∑ j ∈ Finset.range (M+1),
        (j+1:ℝ)*(((J L).card.choose (j+1):ℕ):ℝ)*
          (((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)^(j+1)*
          markedSquareCoefficient M j w χ G) atTop (𝓝 0) := by
  classical
  apply conditioned_marked_moment_of_summed_limits M w χ G ρ J N P Y b target hcut hbase
  · intro j hj k hk
    apply conditioned_marked_actual_offtotal_tendsto M j k w χ G ρ r C₀ hρ hr hC₀
      hw hwcompact hχ hcut hvanish hG hGc hGs J
      (fun L a => markedDimensionOffPairs ((J L).erase a) j k) D N P Y b
    · filter_upwards [hdata] with L hd
      rcases hd with ⟨hL,hD,hDle,hshift,hN,hY,hP,hb,hbc,hbudget⟩
      refine ⟨hL,hD,hDle,hN,hY,hP,hb,hbc,hbudget,?_⟩
      intro a ha
      exact marked_off_pairs_admissible (J L) a (D L) j k ha hshift
    · exact hoffProg j hj k hk
  · intro j hj
    apply conditioned_marked_diagonal_total_tendsto M j w χ G ρ r C₀ hρ hr hC₀
      hw hwcompact hχ hcut hvanish hG hGc hGs J D N P Y b
    · filter_upwards [hdata] with L hd
      rcases hd with ⟨hL,hD,hDle,hshift,hN,hY,hP,hb,hbc,hbudget⟩
      refine ⟨hL,hD,hDle,?_,hN,hY,hP,hb,hbc,hbudget⟩
      intro a ha
      exact marked_diagonal_subsets_admissible (J L) a (D L) j ha hshift
    · exact hdiagProg j hj

#print axioms conditioned_marked_moment_of_progression_savings
end PrimeShifts
