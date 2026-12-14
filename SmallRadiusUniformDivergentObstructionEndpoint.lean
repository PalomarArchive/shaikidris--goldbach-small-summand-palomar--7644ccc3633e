module
public import SmallRadiusUniformListObstructionEndpoint
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- In the divergent-radius regime, the positive missed-prime fraction
is uniform over all lists satisfying the radius-dependent budget. -/
theorem rounded_divergent_radius_uniform_obstruction_le_one
    (ρ σ σ' σ₁ θ τ C : ℝ)
    (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hσσ : σ < σ')
    (hσσ₁ : σ' < σ₁) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ₁+1/2 < τ) (hθ : θ ≤ 1)
    (hC : 0 ≤ C) (R : ℝ → ℕ)
    (hR : Tendsto (fun L : ℝ => (R L:ℝ)/L) atTop atTop)
    (hRupper : ∀ᶠ L : ℝ in atTop, (R L:ℝ) ≤ L^2)
    (hMangoldt : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxMangoldtBlockError (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) q) /
          (roundedFullY θ L:ℝ)) * L^T) atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, ∀ H : Finset ℤ,
      (∀ a ∈ H, a ≠ 0 ∧ a.natAbs ≤ R L) →
      (H.card:ℝ) ≤ C*L / Real.log (Real.log ((R L:ℝ)/L)) →
      δ ≤ (((roundedFullPrimes θ L) \ coveredPrimes (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) H).card:ℝ) /
        (roundedFullPrimes θ L).card := by
  classical
  let S : ℝ → Finset (Finset ℤ) := fun L =>
    (((Finset.Icc (-(R L:ℤ)) (R L:ℤ)).erase 0).powerset).filter
      (fun H => (H.card:ℝ) ≤ C*L / Real.log (Real.log ((R L:ℝ)/L)))
  let score : ℝ → Finset ℤ → ℝ := fun L H =>
    (((roundedFullPrimes θ L) \ coveredPrimes (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) H).card:ℝ) /
      (roundedFullPrimes θ L).card
  have hlog := Real.tendsto_log_atTop.comp hR
  have hdouble := Real.tendsto_log_atTop.comp hlog
  have hne : ∀ᶠ L : ℝ in atTop, (S L).Nonempty := by
    filter_upwards [hdouble.eventually_ge_atTop 1,eventually_ge_atTop (1:ℝ)] with L hd hL
    change 1 ≤ Real.log (Real.log ((R L:ℝ)/L)) at hd
    refine ⟨∅,Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _,?_⟩⟩
    simp only [Finset.card_empty, Nat.cast_zero]
    exact div_nonneg (mul_nonneg hC (by linarith)) (by linarith)
  have hfamily : ∀ F : ℝ → Finset ℤ, (∀ᶠ L : ℝ in atTop, F L ∈ S L) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, δ ≤ score L (F L) := by
    intro F hF
    have hs : ∀ᶠ L : ℝ in atTop,
        (R L:ℝ) ≤ L^2 ∧ ∀ a ∈ F L, a ≠ 0 ∧ a.natAbs ≤ R L := by
      filter_upwards [hRupper,hF] with L hr hf
      have hh := Finset.mem_filter.mp hf
      refine ⟨hr,?_⟩
      intro a ha
      have ha' := Finset.mem_powerset.mp hh.1 ha
      obtain ⟨ha0,hai⟩ := Finset.mem_erase.mp ha'
      have hle := abs_le.mpr (Finset.mem_Icc.mp hai)
      refine ⟨ha0,?_⟩
      rw [← Int.natCast_natAbs] at hle
      exact_mod_cast hle
    have hb : ∀ᶠ L : ℝ in atTop,
        ((F L).card:ℝ) ≤ C*L / Real.log (Real.log ((R L:ℝ)/L)) := by
      filter_upwards [hF] with L hf
      exact (Finset.mem_filter.mp hf).2
    exact rounded_divergent_radius_obstruction_le_one ρ σ σ' σ₁ θ τ C hρ hgap hσσ hσσ₁ hτ hτθ hmargin hθ hC F R hR hs hb hMangoldt
  obtain ⟨δ,hδ,huniform⟩ := finite_family_lower_bound_uniform atTop S score hne hfamily
  refine ⟨δ,hδ,?_⟩
  filter_upwards [huniform] with L hL H hH hbudget
  have hmem : H ∈ S L := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_,hbudget⟩
    intro a ha
    have hle : |a| ≤ (R L:ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast (hH a ha).2
    exact Finset.mem_erase.mpr ⟨(hH a ha).1, Finset.mem_Icc.mpr (abs_le.mp hle)⟩
  exact hL H hmem

#print axioms rounded_divergent_radius_uniform_obstruction_le_one
end PrimeShifts
