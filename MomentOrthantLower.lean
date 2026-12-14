module
public import MomentTestSymmetry
public import MomentTruncatedPaired
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory Set
open scoped ContDiff Topology

/-- The lower L² estimate holds on the positive orthant used in the actual
second-moment coefficient: the test vanishes outside that orthant. -/
theorem truncated_orthant_L2_lower (j M : ℕ) (g χ : ℝ → ℝ) (β ρ Λ : ℝ)
    (hM : 0 < M) (hj : j ≤ M) (hβ : 0 < β) (hΛ : 0 < Λ)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgv : ∃ r : ℝ, 0 < r ∧ ∀ u, u < r → g u = 0)
    (hmass : ∫ u, g u = Real.sqrt Λ) (hsquare : ∫ u, (g u)^2 = 1)
    (hgmoment : (∫ u, u*(g u)^2) < β/2)
    (hχ : ContDiff ℝ ∞ χ) (hc : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hone : ∀ x, |x| ≤ β → χ x = 1) (hcut : ∀ x, ρ ≤ |x| → χ x = 0) :
    let w := fun u : ℝ => (M:ℝ) / Real.sqrt Λ * g ((M:ℝ)*u)
    ((M:ℝ)/Λ)^j / 2 ≤
      ∫ t : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
        (lightTruncatedSimplexIntegrand M j w χ t)^2 := by
  classical
  let w : ℝ → ℝ := fun u => (M:ℝ) / Real.sqrt Λ * g ((M:ℝ)*u)
  let f : (Fin j → ℝ) → ℝ := fun t =>
    (-1:ℝ)^j * χ (∑ i, t i) * ∏ i, w (t i)
  have hMP : (0:ℝ) < M := by exact_mod_cast hM
  have hzero (t : Fin j → ℝ) (i : Fin j) (hi : t i ≤ 0) : f t = 0 := by
    exact scaled_simplex_test_vanish_face j g χ M Λ hMP hgv t i hi
  have hset : MeasurableSet (Set.univ.pi (fun _ : Fin j => Set.Ioi (0:ℝ))) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Ioi)
  have heq : (∫ t : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)), (f t)^2) =
      ∫ t : Fin j → ℝ, (f t)^2 := by
    rw [← integral_indicator hset]
    apply integral_congr_ae
    filter_upwards [] with t
    by_cases ht : ∀ i, 0 < t i
    · simp [Set.mem_pi, ht]
    · push Not at ht
      obtain ⟨i,hi⟩ := ht
      have hz := hzero t i hi
      simp [Set.mem_pi, hz]
  have hbound := scaled_simplex_test_L2_lower j M g χ β ρ Λ hM hj hβ hΛ hg hgc hgv
    hmass hsquare hgmoment hχ hc hone hcut
  change ((M:ℝ)/Λ)^j / 2 ≤ _
  simp only [lightTruncatedSimplexIntegrand, hj, ite_true]
  change ((M:ℝ)/Λ)^j / 2 ≤ ∫ t in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)), (f t)^2
  rw [heq]
  exact hbound

#print axioms truncated_orthant_L2_lower
end PrimeShifts
