module
public import SmallRadiusUniformClasses
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

noncomputable def selectedShiftClasses (H : Finset ℤ) (L C₀ : ℝ) : Finset ℕ := by
  classical
  let W := primorial (smallRadiusCutoff L)
  exact (reducedShiftClasses W).filter fun b =>
    ((H.filter (shiftGoodInClass W b)).card:ℝ) * (((W:ℝ)/(Nat.totient W:ℝ))/L) ≤ C₀

/-- Conditioned second moment on the rounded full block from a single
von Mangoldt saving and the displayed class hypotheses. -/
theorem rounded_full_block_uniform_selected_moment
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
      (∀ a ∈ H L, a ≠ 0 ∧ |a| ≤ D L))
    (hselected : ∀ᶠ L : ℝ in atTop, (selectedShiftClasses (H L) L C₀).Nonempty)
    (hMangoldt : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxMangoldtBlockError (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) q) / (roundedFullY θ L:ℝ)) *
      L^(2*((3*(M+M)+3)+1)+3+⌈((2:ℝ)^(M+M))^2⌉₊+1)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ b ∈ selectedShiftClasses (H L) L C₀,
      |(∑ n ∈ (roundedFullPrimes θ L).filter (fun n => n % primorial (smallRadiusCutoff L) = b),
        Real.log n * (fullSimplexDivisorWeight n M w χ L ((H L).filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) (b))))^2) /
          ((roundedFullY θ L:ℝ) / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) -
      ∑ j ∈ Finset.range (M+1), conditionedClassMain M j w χ ((H L).filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) (b))) L| < ε := by
  let C : ℝ → Finset ℕ := fun L => selectedShiftClasses (H L) L C₀
  let f : ℝ → ℕ → ℝ := fun L b =>
    (∑ n ∈ (roundedFullPrimes θ L).filter (fun n => n % primorial (smallRadiusCutoff L) = b),
      Real.log n * (fullSimplexDivisorWeight n M w χ L ((H L).filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) b)))^2) /
        ((roundedFullY θ L:ℝ) / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) -
    ∑ j ∈ Finset.range (M+1), conditionedClassMain M j w χ ((H L).filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) b)) L
  have hne : ∀ᶠ L : ℝ in atTop, (C L).Nonempty := hselected
  have hselect : ∀ b : ℝ → ℕ, (∀ᶠ L : ℝ in atTop, b L ∈ C L) →
      Tendsto (fun L => f L (b L)) atTop (𝓝 0) := by
    intro b hb
    let J : ℝ → Finset ℤ := fun L => (H L).filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L))
    have hs : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ L^2 ∧
      (∀ a ∈ J L, a ≠ 0 ∧ |a| ≤ D L) ∧
      b L < primorial (smallRadiusCutoff L) ∧
      (b L).Coprime (primorial (smallRadiusCutoff L)) ∧
      (J L).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀ ∧
      (∀ a ∈ J L, shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L) a) := by
      filter_upwards [hstruct,hb] with L h hmem
      have hmem' := Finset.mem_filter.mp hmem
      have hb' : b L < primorial (smallRadiusCutoff L) ∧ (b L).Coprime (primorial (smallRadiusCutoff L)) := by
        simpa [reducedShiftClasses] using hmem'.1
      refine ⟨h.1,h.2.1,h.2.2.1,?_,hb'.1,hb'.2,?_,?_⟩
      · intro a ha
        exact h.2.2.2 a (Finset.mem_filter.mp ha).1
      · exact hmem'.2
      · intro a ha
        exact (Finset.mem_filter.mp ha).2
    exact rounded_full_block_moment_constructed_divisor M w χ ρ r C₀ hρ hr hC₀ hw hwcompact hχ hcut hvanish
      σ σ' σ₁ θ τ hσ hgap hσ' hσσ hτ hτθ hθ hmargin J D b hs hMangoldt
  exact selector_tendsto_implies_uniform atTop C f hne hselect

#print axioms rounded_full_block_uniform_selected_moment
end PrimeShifts
