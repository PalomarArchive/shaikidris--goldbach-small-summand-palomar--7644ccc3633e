module
public import SmallRadiusClassAverage
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Convergence for every choice of an admissible class implies uniform
convergence over each finite class set, even when the sets grow. -/
theorem selector_tendsto_implies_uniform {α β : Type*} [Inhabited β]
    (F : Filter α) (C : α → Finset β) (f : α → β → ℝ)
    (hne : ∀ᶠ x in F, (C x).Nonempty)
    (hselect : ∀ b : α → β, (∀ᶠ x in F, b x ∈ C x) →
      Tendsto (fun x => f x (b x)) F (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x in F, ∀ b ∈ C x, |f x b| < ε := by
  classical
  intro ε hε
  let bad : α → Prop := fun x => ∃ b ∈ C x, ε ≤ |f x b|
  let pick : α → β := fun x =>
    if h : bad x then Classical.choose h
    else if h : (C x).Nonempty then Classical.choose h else default
  have hpick : ∀ᶠ x in F, pick x ∈ C x := by
    filter_upwards [hne] with x hx
    dsimp [pick]
    split
    · next h => exact (Classical.choose_spec h).1
    · exact Classical.choose_spec hx
  have hsmall := (hselect pick hpick).eventually (Metric.ball_mem_nhds (0:ℝ) hε)
  filter_upwards [hsmall] with x hx
  intro b hb
  have hbsmall : |f x (pick x)| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using hx
  by_contra hnot
  have hbad : bad x := ⟨b,hb,le_of_not_gt hnot⟩
  have hlarge : ε ≤ |f x (pick x)| := by
    dsimp [pick]
    rw [dif_pos hbad]
    exact (Classical.choose_spec hbad).2
  linarith

#print axioms selector_tendsto_implies_uniform
end PrimeShifts
