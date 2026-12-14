module
public import SmallRadiusFullAssemblyEndpoint
public import SmallRadiusFullConstructed
public import SmallRadiusFullAssembly
public import SmallRadiusDivisorLevel
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Conditioned second moment on the rounded full block from a single
von Mangoldt saving and the displayed class hypotheses. -/
theorem rounded_full_block_moment_constructed_divisor_le_one
    (M : ℕ) (w χ : ℝ → ℝ) (ρ r C₀ : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (σ σ' σ₁ θ τ : ℝ) (hσ : σ < σ') (hgap : ρ+ρ < σ) (hσ' : 0 < σ') (hσσ : σ' < σ₁)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1) (hmargin : σ₁+1/2 < τ)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (b : ℝ → ℕ)
    (hstruct : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ L^2 ∧
      (∀ a ∈ J L, a ≠ 0 ∧ |a| ≤ D L) ∧
      b L < primorial (smallRadiusCutoff L) ∧
      (b L).Coprime (primorial (smallRadiusCutoff L)) ∧
      (J L).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀ ∧
      (∀ a ∈ J L, shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L) a))
    (hMangoldt : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxMangoldtBlockError (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) q) /
          (roundedFullY θ L:ℝ)) * L^T) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ =>
      (∑ n ∈ (roundedFullPrimes θ L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
        Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) /
          ((roundedFullY θ L:ℝ) / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) -
      ∑ j ∈ Finset.range (M+1), conditionedClassMain M j w χ (J L) L) atTop (𝓝 0) := by
  let N : ℝ → ℕ := fun L => ⌈Real.exp (ρ*L)⌉₊
  have hlevel := rounded_divisor_level_bounds ρ σ hρ hgap
  have hbase : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ a ∈ J L, shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L) a) := by
    filter_upwards [hstruct,hlevel] with L hs hn
    exact ⟨hs.1,hn.1,hs.2.2.2.2.2.2.2⟩
  have hdata : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ L^2 ∧
      (∀ a ∈ J L, a ≠ 0 ∧ |a| ≤ D L) ∧
      Real.exp ((ρ+ρ)*L) ≤ (N L)*(N L) ∧
      b L < primorial (smallRadiusCutoff L) ∧
      (b L).Coprime (primorial (smallRadiusCutoff L)) ∧
      (J L).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀ := by
    filter_upwards [hstruct,hlevel] with L hs hn
    exact ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,by simpa only [Nat.cast_mul] using hn.2.1,
      hs.2.2.2.2.1,hs.2.2.2.2.2.1,hs.2.2.2.2.2.2.1⟩
  have hN : ∀ᶠ L : ℝ in atTop, ((N L*N L:ℕ):ℝ) ≤ Real.exp (σ*L) := by
    filter_upwards [hlevel] with L hn
    exact hn.2.2
  exact rounded_full_block_moment_from_class_data_le_one M w χ ρ r C₀ hρ hr hC₀ hw hwcompact hχ hcut hvanish
    σ σ' σ₁ θ τ hσ hσ' hσσ hτ hτθ hθ hmargin J D N b hbase hdata hN hMangoldt

#print axioms rounded_full_block_moment_constructed_divisor_le_one
end PrimeShifts
