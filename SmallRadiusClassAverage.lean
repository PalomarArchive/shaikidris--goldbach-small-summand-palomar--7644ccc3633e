module
public import SmallRadiusFullList
public import MomentClassCoefficients
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The average of the class-conditioned second-moment main terms is the
finite sum with the paper's reduced-class coefficients. No limiting or
uniformity assumption is used in this identity. -/
theorem conditioned_main_average_identity (M : ℕ) (w χ : ℝ → ℝ)
    (H : Finset ℤ) (L : ℝ) :
    let W := primorial (smallRadiusCutoff L)
    let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
    (∑ b ∈ reducedShiftClasses W,
      ∑ j ∈ Finset.range (M+1),
        conditionedClassMain M j w χ (H.filter (shiftGoodInClass W b)) L) /
      (Nat.totient W:ℝ) =
    ∑ j ∈ Finset.range (M+1), reducedClassCoefficient H W j d *
      (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
        (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ) := by
  intro W d
  have hsingle (j : ℕ) :
      (∑ b ∈ reducedShiftClasses W,
        conditionedClassMain M j w χ (H.filter (shiftGoodInClass W b)) L) =
      (∑ b ∈ reducedShiftClasses W, ((H.filter (shiftGoodInClass W b)).card.choose j:ℝ)) * d^j *
        (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
          (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ) := by
    simp only [conditionedClassMain, ← Finset.sum_mul]
    rfl
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hsingle]
  unfold reducedClassCoefficient
  ring

#print axioms conditioned_main_average_identity
end PrimeShifts
