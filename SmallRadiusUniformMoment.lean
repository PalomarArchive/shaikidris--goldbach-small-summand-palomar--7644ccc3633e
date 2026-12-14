module
public import SmallRadiusUniformClasses
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Conditioned second moment on the rounded full block from a single
von Mangoldt saving and the displayed class hypotheses. -/
theorem rounded_full_block_uniform_class_moment
    (M : ℕ) (w χ : ℝ → ℝ) (ρ r C₀ : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (σ σ' σ₁ θ τ : ℝ) (hσ : σ < σ') (hgap : ρ+ρ < σ) (hσ' : 0 < σ') (hσσ : σ' < σ₁)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ < 1) (hmargin : σ₁+1/2 < τ)
    (H : ℝ → Finset ℤ) (D : ℝ → ℤ)
    (hstruct : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ L^2 ∧
      (∀ a ∈ H L, a ≠ 0 ∧ |a| ≤ D L) ∧
      (H L).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀)
    (hMangoldt : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxMangoldtBlockError (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) q) / (roundedFullY θ L:ℝ)) *
      L^(2*((3*(M+M)+3)+1)+3+⌈((2:ℝ)^(M+M))^2⌉₊+1)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ b ∈ reducedShiftClasses (primorial (smallRadiusCutoff L)),
      |(∑ n ∈ (roundedFullPrimes θ L).filter (fun n => n % primorial (smallRadiusCutoff L) = b),
        Real.log n * (fullSimplexDivisorWeight n M w χ L ((H L).filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) (b))))^2) /
          ((roundedFullY θ L:ℝ) / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) -
      ∑ j ∈ Finset.range (M+1), conditionedClassMain M j w χ ((H L).filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) (b))) L| < ε := by
  let C : ℝ → Finset ℕ := fun L => reducedShiftClasses (primorial (smallRadiusCutoff L))
  let f : ℝ → ℕ → ℝ := fun L b =>
    (∑ n ∈ (roundedFullPrimes θ L).filter (fun n => n % primorial (smallRadiusCutoff L) = b),
      Real.log n * (fullSimplexDivisorWeight n M w χ L ((H L).filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) b)))^2) /
        ((roundedFullY θ L:ℝ) / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) -
    ∑ j ∈ Finset.range (M+1), conditionedClassMain M j w χ ((H L).filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) b)) L
  have hne : ∀ᶠ L : ℝ in atTop, (C L).Nonempty := by
    apply Filter.Eventually.of_forall
    intro L
    apply Finset.card_pos.mp
    rw [show (C L).card = (primorial (smallRadiusCutoff L)).totient from reducedShiftClasses_card _]
    exact Nat.totient_pos.mpr (primorial_pos _)
  have hselect : ∀ b : ℝ → ℕ, (∀ᶠ L : ℝ in atTop, b L ∈ C L) →
      Tendsto (fun L => f L (b L)) atTop (𝓝 0) := by
    intro b hb
    have hs : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ L^2 ∧
      (∀ a ∈ H L, a ≠ 0 ∧ |a| ≤ D L) ∧
      b L < primorial (smallRadiusCutoff L) ∧
      (b L).Coprime (primorial (smallRadiusCutoff L)) ∧
      (H L).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀ := by
      filter_upwards [hstruct,hb] with L h hmem
      have hb' : b L < primorial (smallRadiusCutoff L) ∧ (b L).Coprime (primorial (smallRadiusCutoff L)) := by
        simpa [C,reducedShiftClasses] using hmem
      exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,hb'.1,hb'.2,h.2.2.2.2⟩
    exact rounded_full_block_moment_of_shift_list M w χ ρ r C₀ hρ hr hC₀ hw hwcompact hχ hcut hvanish
      σ σ' σ₁ θ τ hσ hgap hσ' hσσ hτ hτθ hθ hmargin H D b hs hMangoldt
  exact selector_tendsto_implies_uniform atTop C f hne hselect

#print axioms rounded_full_block_uniform_class_moment
end PrimeShifts
