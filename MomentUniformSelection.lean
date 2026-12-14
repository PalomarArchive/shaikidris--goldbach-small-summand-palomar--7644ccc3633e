module
public import MomentPrimeHitCancellation
public import DensityOneLowerAssembly
@[expose] public section
namespace PrimeShifts
open Filter

/-- If an eventual assertion holds for every choice function, then one
common eventual threshold works for every choice at each index. This does
not establish hypotheses required to apply such an assertion to every
choice function. -/
theorem eventually_forall_of_all_selections {α β : Type*} [Nonempty β]
    (F : Filter α) (P : α → β → Prop)
    (h : ∀ f : α → β, ∀ᶠ x in F, P x (f x)) :
    ∀ᶠ x in F, ∀ b, P x b := by
  classical
  let f : α → β := fun x => if hx : ∃ b, ¬ P x b then Classical.choose hx else Classical.choice ‹Nonempty β›
  filter_upwards [h f] with x hx
  intro b
  by_contra hn
  have hex : ∃ b, ¬ P x b := ⟨b, hn⟩
  have hbad : ¬ P x (f x) := by
    dsimp [f]
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  exact hbad hx

/-- Conditional estimates can be uniformized by selection only when the
conditional estimate is available for every selection, with a common error. -/
theorem eventually_uniform_implication_of_all_selections {α β : Type*} [Nonempty β]
    (F : Filter α) (A B : α → β → Prop)
    (h : ∀ f : α → β, ∀ᶠ x in F, A x (f x) → B x (f x)) :
    ∀ᶠ x in F, ∀ b, A x b → B x b :=
  eventually_forall_of_all_selections F (fun x b => A x b → B x b) h

/-- A fixed positive moment gap and fourth-moment bound valid for every
selected list family yield one eventual bound for all eligible lists. -/
theorem uniform_prime_miss_moments_of_all_selections
    (θ a b C : ℝ) (eligible : ℝ → Finset ℤ → Prop)
    (h : ∀ H : ℝ → Finset ℤ, ∀ᶠ x : ℝ in atTop,
      eligible x (H x) → PrimeMissMoments x (x ^ θ) (H x) a b C) :
    ∀ᶠ x : ℝ in atTop, ∀ H : Finset ℤ,
      eligible x H → PrimeMissMoments x (x ^ θ) H a b C :=
  eventually_uniform_implication_of_all_selections atTop eligible
    (fun x H => PrimeMissMoments x (x ^ θ) H a b C) h

#print axioms uniform_prime_miss_moments_of_all_selections
#print axioms eventually_forall_of_all_selections
#print axioms eventually_uniform_implication_of_all_selections
end PrimeShifts
