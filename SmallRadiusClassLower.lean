module
public import SmallRadiusSelectedMoment
public import MomentOrthantLower
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The coefficient sum for one conditioned class, before applying the
common orthant energy lower bound. -/
noncomputable def conditionedClassMass (M : ℕ) (J : Finset ℤ) (L Λ : ℝ) : ℝ :=
  let W := primorial (smallRadiusCutoff L)
  let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
  ∑ j ∈ Finset.range (M+1), (J.card.choose j:ℝ) * d^j * ((M:ℝ)/Λ)^j

theorem conditioned_class_mass_ge_one (M : ℕ) (J : Finset ℤ) (L Λ : ℝ)
    (hL : 0 < L) (hΛ : 0 < Λ) : 1 ≤ conditionedClassMass M J L Λ := by
  unfold conditionedClassMass
  have hd : 0 ≤ ((primorial (smallRadiusCutoff L):ℝ) /
      (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L := by positivity
  have hh := Finset.single_le_sum (f := fun j : ℕ =>
    (J.card.choose j:ℝ) * (((primorial (smallRadiusCutoff L):ℝ) /
      (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)^j * ((M:ℝ)/Λ)^j)
    (s := Finset.range (M+1)) (a := 0) ?_ (Finset.mem_range.mpr (by omega))
  · simpa using hh
  · intro j hj
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hd _))
      (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hΛ.le) _)

/-- The normalized paper test makes every conditioned main term at least
half its corresponding coefficient times the test scale. -/
theorem conditioned_main_lower (M : ℕ) (g χ : ℝ → ℝ) (β ρ Λ L : ℝ) (J : Finset ℤ)
    (hM : 0 < M) (hβ : 0 < β) (hΛ : 0 < Λ) (hL : 0 < L)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgv : ∃ r : ℝ, 0 < r ∧ ∀ u, u < r → g u = 0)
    (hmass : ∫ u, g u = Real.sqrt Λ) (hsquare : ∫ u, (g u)^2 = 1)
    (hgmoment : (∫ u, u*(g u)^2) < β/2)
    (hχ : ContDiff ℝ ∞ χ) (hc : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hone : ∀ x, |x| ≤ β → χ x = 1) (hcut : ∀ x, ρ ≤ |x| → χ x = 0) :
    conditionedClassMass M J L Λ / 2 ≤
      ∑ j ∈ Finset.range (M+1), conditionedClassMain M j
        (fun u => (M:ℝ) / Real.sqrt Λ * g ((M:ℝ)*u)) χ J L := by
  have hd : 0 ≤ ((primorial (smallRadiusCutoff L):ℝ) /
      (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L := by positivity
  unfold conditionedClassMass
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro j hj
  have hjM : j ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hlower := truncated_orthant_L2_lower j M g χ β ρ Λ hM hjM hβ hΛ hg hgc hgv
    hmass hsquare hgmoment hχ hc hone hcut
  have hcoef : 0 ≤ (J.card.choose j:ℝ) *
      (((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)^j :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hd _)
  have hh := mul_le_mul_of_nonneg_left hlower hcoef
  unfold conditionedClassMain
  dsimp only
  linarith

#print axioms conditioned_class_mass_ge_one
#print axioms conditioned_main_lower
end PrimeShifts
