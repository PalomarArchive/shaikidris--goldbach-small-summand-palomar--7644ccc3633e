module
public import SmallRadiusFullConstructed
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Conditioned second moment on the rounded full block from a single
von Mangoldt saving and the displayed class hypotheses. -/
theorem rounded_full_block_moment_of_shift_list
    (M : ℕ) (w χ : ℝ → ℝ) (ρ r C₀ : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (σ σ' σ₁ θ τ : ℝ) (hσ : σ < σ') (hgap : ρ+ρ < σ) (hσ' : 0 < σ') (hσσ : σ' < σ₁)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ < 1) (hmargin : σ₁+1/2 < τ)
    (H : ℝ → Finset ℤ) (D : ℝ → ℤ) (b : ℝ → ℕ)
    (hstruct : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ L^2 ∧
      (∀ a ∈ H L, a ≠ 0 ∧ |a| ≤ D L) ∧
      b L < primorial (smallRadiusCutoff L) ∧
      (b L).Coprime (primorial (smallRadiusCutoff L)) ∧
      (H L).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀)
    (hMangoldt : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxMangoldtBlockError (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) q) / (roundedFullY θ L:ℝ)) *
      L^(2*((3*(M+M)+3)+1)+3+⌈((2:ℝ)^(M+M))^2⌉₊+1)) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ =>
      (∑ n ∈ (roundedFullPrimes θ L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
        Real.log n * (fullSimplexDivisorWeight n M w χ L ((H L).filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L))))^2) /
          ((roundedFullY θ L:ℝ) / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) -
      ∑ j ∈ Finset.range (M+1), conditionedClassMain M j w χ ((H L).filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L))) L) atTop (𝓝 0) := by
  let J : ℝ → Finset ℤ := fun L => (H L).filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L))
  have hstruct' : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ L^2 ∧
      (∀ a ∈ J L, a ≠ 0 ∧ |a| ≤ D L) ∧
      b L < primorial (smallRadiusCutoff L) ∧
      (b L).Coprime (primorial (smallRadiusCutoff L)) ∧
      (J L).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀ ∧
      (∀ a ∈ J L, shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L) a) := by
    filter_upwards [hstruct] with L hs
    rcases hs with ⟨hL,hD,hDL,hsh,hb,hbc,hsize⟩
    refine ⟨hL,hD,hDL,?_,hb,hbc,?_,?_⟩
    · intro a ha
      exact hsh a (Finset.mem_filter.mp ha).1
    · have hc : ((J L).card:ℝ) ≤ (H L).card := by
        have hn : (J L).card ≤ (H L).card := by
          simpa only [J] using Finset.card_filter_le (H L) (shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L))
        exact_mod_cast hn
      exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans hsize
    · intro a ha
      exact (Finset.mem_filter.mp ha).2
  exact rounded_full_block_moment_constructed_divisor M w χ ρ r C₀ hρ hr hC₀ hw hwcompact hχ hcut hvanish
    σ σ' σ₁ θ τ hσ hgap hσ' hσσ hτ hτθ hθ hmargin J D b hstruct' hMangoldt

#print axioms rounded_full_block_moment_of_shift_list
end PrimeShifts
