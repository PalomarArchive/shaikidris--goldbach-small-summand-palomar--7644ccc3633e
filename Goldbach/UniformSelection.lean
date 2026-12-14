module
public import MomentUniformSelection
@[expose] public section
namespace GoldbachEvenClasses
open Filter PrimeShifts

/-- If every eventually eligible selection has the eventual bound, and an
eventually eligible fallback exists, the bound is uniform over eligible choices. -/
theorem eventually_uniform_of_eventually_eligible_selections {α β : Type*} [Nonempty β]
    (F : Filter α) (A B : α → β → Prop) (fallback : α → β)
    (hdefault : ∀ᶠ x in F, A x (fallback x))
    (h : ∀ f : α → β, (∀ᶠ x in F, A x (f x)) → ∀ᶠ x in F, B x (f x)) :
    ∀ᶠ x in F, ∀ b, A x b → B x b := by
  classical
  apply eventually_uniform_implication_of_all_selections F A B
  intro f
  let g : α → β := fun x => if A x (f x) then f x else fallback x
  have hg : ∀ᶠ x in F, A x (g x) := by
    filter_upwards [hdefault] with x hx
    by_cases ha : A x (f x)
    · simpa [g,ha] using ha
    · simpa [g,ha] using hx
  filter_upwards [h g hg] with x hx ha
  simpa [g,ha] using hx

#print axioms eventually_uniform_of_eventually_eligible_selections
end GoldbachEvenClasses
