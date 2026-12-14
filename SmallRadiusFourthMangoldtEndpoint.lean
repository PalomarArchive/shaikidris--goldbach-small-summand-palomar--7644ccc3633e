module
public import SmallRadiusRoundedFourthEndpoint
public import SmallRadiusPrimeBigOEndpoint
public import SmallRadiusRoundedGeometry
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The selected-class fourth moment on rounded blocks is bounded under
all-power von Mangoldt progression savings, including prime-power removal. -/
theorem rounded_selected_fourth_of_mangoldt_savings_le_one
    (M : ℕ) (w χ : ℝ → ℝ) (ρ σ σ' σ₁ θ τ C₀ : ℝ)
    (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hσσ : σ < σ')
    (hσσ₁ : σ' < σ₁) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ₁+1/2 < τ) (hθ : θ ≤ 1) (hC₀ : 0 < C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (H : ℝ → Finset ℤ) (D : ℝ → ℤ)
    (hstruct : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ ∀ a ∈ H L, a ≠ 0 ∧ |a| ≤ D L)
    (hweights : ∀ᶠ L : ℝ in atTop,
      (∑ h ∈ H L, truncatedShiftWeight (smallRadiusCutoff L) h) ≤ C₀*L/4)
    (hMangoldt : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxMangoldtBlockError (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) q) /
          (roundedFullY θ L:ℝ)) * L^T) atTop (𝓝 0)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ b ∈ selectedShiftClasses (H L) L C₀,
      |(∑ n ∈ (roundedFullPrimes θ L).filter (fun n => n % primorial (smallRadiusCutoff L) = b),
        Real.log n * (fullSimplexDivisorWeight n M w χ L
          ((H L).filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) b)))^4) /
          ((roundedFullY θ L:ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))| ≤ A := by
  have hσθ : σ' < θ := by linarith
  have hσ' : 0 < σ' := by linarith
  apply rounded_selected_fourth_of_bigO_savings_le_one M w χ ρ σ σ' θ C₀ hρ hgap hσσ hσθ hθ hC₀ hw hwcompact hχ hcut H D hstruct hweights
  exact rounded_full_prime_bigO_of_mangoldt_le_one σ' σ₁ θ τ hσ' hσσ₁ hτ hτθ hθ hmargin hMangoldt

#print axioms rounded_selected_fourth_of_mangoldt_savings_le_one
end PrimeShifts
