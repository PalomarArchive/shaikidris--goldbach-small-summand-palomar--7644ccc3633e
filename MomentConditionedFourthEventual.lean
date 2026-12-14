module
public import MomentConditionedFourthBlock
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Under a class-density budget and unit bound on the weighted progression
error, each fixed-dimension conditioned fourth-moment block is bounded. -/
theorem conditioned_four_dimension_eventual_bound
    (M j k l m : ℕ) (w χ : ℝ → ℝ) (ρ C₀ : ℝ) (hρ : 0 < ρ) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y : ℝ) (b : ℕ),
      1 ≤ D → (D:ℝ) ≤ L^2 → (∀ a ∈ J, a ≠ 0 ∧ |a| ≤ D) →
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ N → 0 < Y →
      (∀ p ∈ P, p.Prime ∧ N < p) →
      let W := primorial (smallRadiusCutoff L)
      b < W → b.Coprime W →
      (J.card:ℝ)*(((W:ℝ)/(Nat.totient W:ℝ))/L) ≤ C₀ →
      (J.card:ℝ)^((j+k)+(l+m)) *
        conditionedMarkedProgressionError ((j+k)+(l+m)) N P Y L ≤ 1 →
      |∑ p ∈ fourDimensionFamily J j k l m,
        conditionedFourDimensionCorrelation M j k l m w χ L N P (Y/(Nat.totient W:ℝ)) W b p| ≤ H := by
  obtain ⟨A,B,hA,hB,hbound⟩ := conditioned_four_dimension_correlation_bound M j k l m w χ ρ hρ hw hwcompact hχ hcut
  refine ⟨B+A*∑ t ∈ Finset.range (((j+k)+(l+m))+1), (16*C₀)^t, ?_, ?_⟩
  · apply add_nonneg hB
    exact mul_nonneg hA (Finset.sum_nonneg (fun t ht => pow_nonneg (by positivity) _))
  filter_upwards [hbound,eventually_gt_atTop (0:ℝ)] with L hL hLpos
  intro J D N P Y b hD hDle hshift hN hY hP
  dsimp only
  intro hb hbc hsize hprog
  have hd : 0 ≤ (((primorial (smallRadiusCutoff L):ℝ)/
      (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) := by positivity
  have hgeom : ∑ t ∈ Finset.range (((j+k)+(l+m))+1),
      (16*(J.card:ℝ)*(((primorial (smallRadiusCutoff L):ℝ)/
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L))^t ≤
      ∑ t ∈ Finset.range (((j+k)+(l+m))+1), (16*C₀)^t := by
    apply Finset.sum_le_sum
    intro t ht
    apply pow_le_pow_left₀ (by positivity)
    nlinarith
  have he := mul_le_mul_of_nonneg_left hprog hB
  have hg := mul_le_mul_of_nonneg_left hgeom hA
  have hh := hL J D N P Y b hD hDle hshift hN hY hP hb hbc
  nlinarith

#print axioms conditioned_four_dimension_eventual_bound
end PrimeShifts
