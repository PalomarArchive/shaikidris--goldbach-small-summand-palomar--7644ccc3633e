module
public import MomentConditionedMarkedTransfer
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

theorem conditioned_marked_moment_of_pair_savings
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
    (hpair : ∀ j ≤ M, ∀ k ≤ M, Tendsto (fun L : ℝ => ((J L).card:ℝ)^((1+1)+(j+k)) *
      conditionedProgressionError ((1+1)+(j+k)) ((N L)^2) (P L) (Y L) L) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ =>
      (∑ a ∈ J L, (∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
        Real.log n * ((fullPrimeMarker (target L a n) L G)^2 *
          (simplexDeletedWeight (N L) n M w χ L (J L) a)^2)) /
          (Y L/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))) -
      ∑ j ∈ Finset.range (M+1),
        (j+1:ℝ)*(((J L).card.choose (j+1):ℕ):ℝ)*
          (((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)^(j+1)*
          markedSquareCoefficient M j w χ G) atTop (𝓝 0) := by
  apply conditioned_marked_moment_of_progression_savings M w χ G ρ r C₀ hρ hr hC₀
    hw hwcompact hχ hcut hvanish hG hGc hGs J D N P Y b target hbase hdata
  · intro j hj k hk
    apply conditioned_marked_saving_of_pair_saving j k J N P Y
    · filter_upwards [hdata] with L hd
      rcases hd with ⟨_,_,_,_,_,hY,_⟩
      exact hY.le
    · exact hpair j hj k hk
  · intro j hj
    have ho := conditioned_marked_saving_of_pair_saving j j J N P Y
      (by filter_upwards [hdata] with L hd; rcases hd with ⟨_,_,_,_,_,hY,_⟩; exact hY.le)
      (hpair j hj j hj)
    apply squeeze_zero_norm' _ ho
    filter_upwards [hdata] with L hd
    rcases hd with ⟨_,_,_,_,_,hY,_⟩
    have he : 0 ≤ conditionedMarkedProgressionError ((1+1)+(j+j)) ((N L)^4) (P L) (Y L) L := by
      dsimp [conditionedMarkedProgressionError]
      apply div_nonneg _ (div_nonneg hY.le (by positivity))
      exact Finset.sum_nonneg (fun q hq => mul_nonneg (by positivity) (maxReducedProgressionError_nonneg (P L) (Y L) _))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) he)]
    apply mul_le_mul_of_nonneg_right _ he
    by_cases hn : (J L).card = 0
    · simp [hn]
    · have h1 : (1:ℝ) ≤ (J L).card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      exact pow_le_pow_right₀ h1 (by omega)

#print axioms conditioned_marked_moment_of_pair_savings
end PrimeShifts
