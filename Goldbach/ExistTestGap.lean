module
public import Goldbach.ConstructedTestGap
public import MomentPreparedData
@[expose] public section
namespace GoldbachEvenClasses
open Finset MeasureTheory Set PrimeShifts
open scoped ContDiff Topology

/-- For every positive support radius and nonnegative padding constant,
the existing smooth cancellation construction provides tests with the
strict limiting second-versus-hit moment gap. -/
theorem exists_goldbach_strict_gap_tests (ρ C : ℝ) (G : ℝ → ℝ)
    (hρ : 0 < ρ) (hC : 0 ≤ C) :
    ∃ (M : ℕ) (w χ : ℝ → ℝ) (r : ℝ),
      0 < r ∧ ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      ContDiff ℝ ∞ χ ∧ (∀ x, ρ ≤ |x| → χ x = 0) ∧
      (∀ x, x < r → w x = 0) ∧
      (∑ j ∈ range (M+1), (j+1:ℝ) *
        ((4*(C+1))^(j+1)/((j+1).factorial:ℝ)) * markedSquareCoefficient M j w χ G) <
      ∑ j ∈ range (M+1), ((4*(C+1))^j/(j.factorial:ℝ)) *
        (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Ioi (0:ℝ)),
          (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ) := by
  let α : ℝ := 4*(C+1)
  let Λ : ℝ := 4*α
  let β : ℝ := ρ/2
  have hα : 0 < α := by dsimp [α]; positivity
  have hΛ : 0 < Λ := by dsimp [Λ]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβρ : β < ρ := by dsimp [β]; linarith
  obtain ⟨g,χ,B,M,hg,hgc,hgn,hgv,hmass,hsquare,hgmoment,hχ,hχc,hc,hone,hcut,hB,hlip,hM,hsmall⟩ :=
    exists_prepared_cancellation_data Λ β ρ α G hΛ hβ hβρ
  let w : ℝ → ℝ := fun u => (M:ℝ) / Real.sqrt Λ * g ((M:ℝ)*u)
  obtain ⟨r,hr,hgr⟩ := hgv
  have hMP : (0:ℝ) < M := by exact_mod_cast hM
  have hw : ContDiff ℝ ∞ w := contDiff_const.mul (hg.comp (contDiff_const.mul contDiff_id))
  have hwc : HasCompactSupport w := by
    have hh : HasCompactSupport (fun u : ℝ => g ((M:ℝ)*u)) := by
      simpa only [smul_eq_mul] using hgc.comp_smul (ne_of_gt hMP)
    exact hh.mul_left
  have hwzero : ∀ x, x < r/(M:ℝ) → w x = 0 := by
    intro x hx
    have hx' : (M:ℝ)*x < r := by
      have hh := (lt_div_iff₀ hMP).mp hx
      nlinarith
    dsimp [w]
    rw [hgr _ hx',mul_zero]
  have hstrict := constructed_test_limiting_gap M α Λ β ρ B g χ G hM hα.le hΛ
    (by dsimp [Λ]; linarith) hβ hB hg hgc hgn ⟨r,hr,hgr⟩ hmass hsquare hgmoment
    hχ hc hone hcut hlip hsmall
  refine ⟨M,w,χ,r/(M:ℝ),div_pos hr hMP,hw,hwc,hχ,hcut,hwzero,?_⟩
  simpa only [α,w] using hstrict

#print axioms exists_goldbach_strict_gap_tests
end GoldbachEvenClasses
