module
public import SmallRadiusSelectedBudgetEndpoint
public import SmallRadiusSelectedSecondLower
public import SmallRadiusClassLower
public import SmallRadiusSelectedBudget
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

theorem selected_class_second_moment_lower_le_one
    (M : ℕ) (w χ : ℝ → ℝ) (ρ r C₀ : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 < C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (g : ℝ → ℝ) (β Λ : ℝ) (hM : 0 < M) (hβ : 0 < β) (hΛ : 0 < Λ)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgv : ∃ s : ℝ, 0 < s ∧ ∀ u, u < s → g u = 0)
    (hmass : ∫ u, g u = Real.sqrt Λ) (hsquare : ∫ u, (g u)^2 = 1)
    (hgmoment : (∫ u, u*(g u)^2) < β/2)
    (hc : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hone : ∀ x, |x| ≤ β → χ x = 1)
    (hwformula : w = fun u => (M:ℝ) / Real.sqrt Λ * g ((M:ℝ)*u))
    (σ σ' σ₁ θ τ : ℝ) (hσ : σ < σ') (hgap : ρ+ρ < σ) (hσ' : 0 < σ') (hσσ : σ' < σ₁)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1) (hmargin : σ₁+1/2 < τ)
    (H : ℝ → Finset ℤ) (D : ℝ → ℤ)
    (hstruct : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ L^2 ∧
      (∀ a ∈ H L, a ≠ 0 ∧ |a| ≤ D L))
    (hweights : ∀ᶠ L : ℝ in atTop,
      (∑ h ∈ H L, truncatedShiftWeight (smallRadiusCutoff L) h) ≤ C₀*L/4)
    (hMangoldt : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxMangoldtBlockError (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) q) /
          (roundedFullY θ L:ℝ)) * L^T) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ b ∈ selectedShiftClasses (H L) L C₀,
      conditionedClassMass M ((H L).filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) b)) L Λ / 2 - ε ≤
      (∑ n ∈ (roundedFullPrimes θ L).filter (fun n => n % primorial (smallRadiusCutoff L) = b),
        Real.log n * (fullSimplexDivisorWeight n M w χ L ((H L).filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) b)))^2) /
          ((roundedFullY θ L:ℝ) / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) := by
  intro ε hε
  have he := rounded_full_block_selected_moment_of_weight_budget_le_one M w χ ρ r C₀ hρ hr hC₀
    hw hwcompact hχ hcut hvanish σ σ' σ₁ θ τ hσ hgap hσ' hσσ hτ hτθ hθ hmargin H D hstruct hweights hMangoldt ε hε
  filter_upwards [he,hstruct] with L he hs b hb
  have hl := conditioned_main_lower M g χ β ρ Λ L
    ((H L).filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) b))
    hM hβ hΛ hs.1 hg hgc hgv hmass hsquare hgmoment hχ hc hone hcut
  rw [← hwformula] at hl
  have he' := he b hb
  have he'' := (abs_lt.mp he').1
  linarith

#print axioms selected_class_second_moment_lower_le_one
end PrimeShifts
