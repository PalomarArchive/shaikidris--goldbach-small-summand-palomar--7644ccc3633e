module
public import CorrelationKernelTail
@[expose] public section
namespace PrimeShifts
open MeasureTheory Filter

/-- Combine retained-region error and the two complementary tails. -/
theorem norm_integral_sub_le_box_and_tails {E : Type*}
    [MeasurableSpace E] (μ : Measure E) (s : Set E) (hs : MeasurableSet s)
    (F G : E → ℂ) (hF : Integrable F μ) (hG : Integrable G μ) :
    ‖(∫ x, F x ∂μ) - ∫ x, G x ∂μ‖ ≤
      ‖∫ x, s.indicator (fun x => F x - G x) x ∂μ‖ +
      ‖∫ x, sᶜ.indicator F x ∂μ‖ +
      ‖∫ x, sᶜ.indicator G x ∂μ‖ := by
  classical
  let A : E → ℂ := s.indicator (fun x => F x - G x)
  let B : E → ℂ := sᶜ.indicator F
  let C : E → ℂ := sᶜ.indicator G
  have hA : Integrable A μ := (hF.sub hG).indicator hs
  have hB : Integrable B μ := hF.indicator hs.compl
  have hC : Integrable C μ := hG.indicator hs.compl
  have heq : (fun x => F x - G x) = fun x => A x + B x - C x := by
    funext x
    by_cases hx : x ∈ s <;> simp [A,B,C,Set.indicator, hx]
  have hi : (∫ x, F x ∂μ) - ∫ x, G x ∂μ =
      (∫ x, A x ∂μ) + (∫ x, B x ∂μ) - (∫ x, C x ∂μ) := by
    rw [← integral_sub hF hG, heq]
    change ∫ x, ((A+B)-C) x ∂μ = _
    rw [integral_sub' (hA.add hB) hC, integral_add' hA hB]
  rw [hi]
  calc
    _ ≤ ‖(∫ x, A x ∂μ) + (∫ x, B x ∂μ)‖ + ‖∫ x, C x ∂μ‖ := norm_sub_le _ _
    _ ≤ (‖∫ x, A x ∂μ‖ + ‖∫ x, B x ∂μ‖) + ‖∫ x, C x ∂μ‖ := by linarith [norm_add_le (∫ x, A x ∂μ) (∫ x, B x ∂μ)]
    _ = _ := rfl

#print axioms norm_integral_sub_le_box_and_tails
end PrimeShifts
