module
public import SmallRadiusRadiusObstructions
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- For finite admissible families, a lower bound for every selected family
has one common positive constant: choose a pointwise minimizer. -/
theorem finite_family_lower_bound_uniform {α β : Type*} [Inhabited β]
    (F : Filter α) (S : α → Finset β) (score : α → β → ℝ)
    (hne : ∀ᶠ x in F, (S x).Nonempty)
    (hfamily : ∀ f : α → β, (∀ᶠ x in F, f x ∈ S x) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x in F, δ ≤ score x (f x)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x in F, ∀ b ∈ S x, δ ≤ score x b := by
  classical
  let pick : α → β := fun x =>
    if hx : (S x).Nonempty then Classical.choose (Finset.exists_min_image (S x) (score x) hx) else default
  have hpick : ∀ᶠ x in F, pick x ∈ S x ∧ ∀ b ∈ S x, score x (pick x) ≤ score x b := by
    filter_upwards [hne] with x hx
    dsimp [pick]
    rw [dif_pos hx]
    exact Classical.choose_spec (Finset.exists_min_image (S x) (score x) hx)
  obtain ⟨δ,hδ,hbound⟩ := hfamily pick (hpick.mono (fun _ h => h.1))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hpick,hbound] with x hp hb b hmem
  exact hb.trans (hp.2 b hmem)

/-- For bounded radius, the positive missed fraction is uniform over every
admissible signed shift list, conditional on the common progression input. -/
theorem rounded_bounded_radius_uniform_obstruction
    (ρ σ σ' σ₁ θ τ B : ℝ)
    (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hσσ : σ < σ')
    (hσσ₁ : σ' < σ₁) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ₁+1/2 < τ) (hθ : θ < 1)
    (hB : 0 ≤ B) (D : ℝ → ℤ)
    (hD : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ (D L:ℝ) ≤ B*L)
    (hMangoldt : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxMangoldtBlockError (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) q) /
          (roundedFullY θ L:ℝ)) * L^T) atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
      (∀ a ∈ H, a ≠ 0 ∧ |a| ≤ D L) →
      δ ≤ (((roundedFullPrimes θ L) \ coveredPrimes (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) H).card:ℝ) /
        (roundedFullPrimes θ L).card := by
  classical
  let S : ℝ → Finset (Finset ℤ) := fun L => ((Finset.Icc (-(D L)) (D L)).erase 0).powerset
  let score : ℝ → Finset ℤ → ℝ := fun L H =>
    (((roundedFullPrimes θ L) \ coveredPrimes (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) H).card:ℝ) /
      (roundedFullPrimes θ L).card
  have hne : ∀ᶠ L : ℝ in atTop, (S L).Nonempty := by
    exact Filter.Eventually.of_forall (fun L => ⟨∅,Finset.empty_mem_powerset _⟩)
  have hfamily : ∀ F : ℝ → Finset ℤ, (∀ᶠ L : ℝ in atTop, F L ∈ S L) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, δ ≤ score L (F L) := by
    intro F hF
    have hs : ∀ᶠ L : ℝ in atTop,
        0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ ∀ a ∈ F L, a ≠ 0 ∧ |a| ≤ D L := by
      filter_upwards [hD,hF] with L hd hf
      refine ⟨hd.1,hd.2.1,hd.2.2.1,?_⟩
      intro a ha
      have hh := Finset.mem_powerset.mp hf ha
      have ⟨ha0,hai⟩ := Finset.mem_erase.mp hh
      exact ⟨ha0,abs_le.mpr (Finset.mem_Icc.mp hai)⟩
    have hl : ∀ᶠ L : ℝ in atTop, (D L:ℝ) ≤ B*L := hD.mono (fun _ h => h.2.2.2)
    exact rounded_bounded_radius_obstruction ρ σ σ' σ₁ θ τ B hρ hgap hσσ hσσ₁ hτ hτθ hmargin hθ hB F D hs hl hMangoldt
  obtain ⟨δ,hδ,huniform⟩ := finite_family_lower_bound_uniform atTop S score hne hfamily
  refine ⟨δ,hδ,?_⟩
  filter_upwards [huniform] with L hL H hH
  have hmem : H ∈ S L := by
    apply Finset.mem_powerset.mpr
    intro a ha
    exact Finset.mem_erase.mpr ⟨(hH a ha).1, Finset.mem_Icc.mpr (abs_le.mp (hH a ha).2)⟩
  exact hL H hmem

#print axioms finite_family_lower_bound_uniform
#print axioms rounded_bounded_radius_uniform_obstruction
end PrimeShifts
