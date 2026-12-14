module
public import SmallRadiusSelectedBudget
public import SmallRadiusBudgetAsymptotic
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Conditioned second moment on the rounded full block from a single
von Mangoldt saving and the displayed class hypotheses. -/
theorem divergent_radius_selected_moment_of_list_budget
    (M : ℕ) (w χ : ℝ → ℝ) (ρ r C : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC : 0 ≤ C)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (σ σ' σ₁ θ τ : ℝ) (hσ : σ < σ') (hgap : ρ+ρ < σ) (hσ' : 0 < σ') (hσσ : σ' < σ₁)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ < 1) (hmargin : σ₁+1/2 < τ)
    (H : ℝ → Finset ℤ) (D : ℝ → ℤ)
    (hstruct : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ L^2 ∧
      (∀ a ∈ H L, a ≠ 0 ∧ |a| ≤ D L))
    (R : ℝ → ℕ) (hR : Tendsto (fun L : ℝ => (R L:ℝ)/L) atTop atTop)
    (hshift : ∀ᶠ L : ℝ in atTop, ∀ h ∈ H L, h ≠ 0 ∧ h.natAbs ≤ R L)
    (hbudget : ∀ᶠ L : ℝ in atTop,
      (H L).card ≤ C*L / Real.log (Real.log ((R L:ℝ)/L)))
    (hMangoldt : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxMangoldtBlockError (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) q) / (roundedFullY θ L:ℝ)) *
      L^(2*((3*(M+M)+3)+1)+3+⌈((2:ℝ)^(M+M))^2⌉₊+1)) atTop (𝓝 0)) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      (∀ᶠ L : ℝ in atTop,
        ((reducedShiftClasses (primorial (smallRadiusCutoff L))).card:ℝ) ≤
          2*((selectedShiftClasses (H L) L C₀).card:ℝ)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ b ∈ selectedShiftClasses (H L) L C₀,
      |(∑ n ∈ (roundedFullPrimes θ L).filter (fun n => n % primorial (smallRadiusCutoff L) = b),
        Real.log n * (fullSimplexDivisorWeight n M w χ L ((H L).filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) (b))))^2) /
          ((roundedFullY θ L:ℝ) / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) -
      ∑ j ∈ Finset.range (M+1), conditionedClassMain M j w χ ((H L).filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) (b))) L| < ε := by
  obtain ⟨A,hA,hweight⟩ := radius_dependent_weight_budget_eventually C hC R hR
  let C₀ : ℝ := 4*A*(6*C+2)+1
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hweights : ∀ᶠ L : ℝ in atTop,
      (∑ h ∈ H L, truncatedShiftWeight (smallRadiusCutoff L) h) ≤ C₀*L/4 := by
    filter_upwards [hweight,hshift,hbudget,eventually_ge_atTop (1:ℝ)] with L hw hs hb hL
    have hh := hw (smallRadiusCutoff L) (H L) hs hb
    have hc : A*(6*C+2)*L ≤ C₀*L/4 := by dsimp [C₀]; nlinarith
    exact hh.trans hc
  refine ⟨C₀,hC₀,?_,?_⟩
  · filter_upwards [hstruct,hweights,smallRadiusCutoff_tendsto.eventually_ge_atTop 2] with L hs hw hK
    exact selected_half_of_truncated_weight_sum (H L) L C₀ hs.1 hC₀ hK hw
  · exact rounded_full_block_selected_moment_of_weight_budget M w χ ρ r C₀ hρ hr hC₀ hw hwcompact hχ hcut hvanish
      σ σ' σ₁ θ τ hσ hgap hσ' hσσ hτ hτθ hθ hmargin H D hstruct hweights hMangoldt

#print axioms divergent_radius_selected_moment_of_list_budget
end PrimeShifts
