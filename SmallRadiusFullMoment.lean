module
public import SmallRadiusFullMomentGeometry
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

noncomputable def roundedFullX (L : ℝ) : ℕ := ⌈Real.exp L⌉₊
noncomputable def roundedFullY (θ L : ℝ) : ℕ := ⌊Real.exp (θ*L)⌋₊
noncomputable def roundedFullPrimes (θ L : ℝ) : Finset ℕ :=
  primesInBlock (roundedFullX L:ℝ) (roundedFullY θ L:ℝ)

/-- Conditioned second moment on the rounded full block from a single
von Mangoldt saving and the displayed class hypotheses. -/
theorem rounded_full_block_conditioned_second_moment
    (M : ℕ) (w χ : ℝ → ℝ) (ρ r C₀ : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (σ σ' σ₁ θ τ : ℝ) (hσ : σ < σ') (hσ' : 0 < σ') (hσσ : σ' < σ₁)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ < 1) (hmargin : σ₁+1/2 < τ)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (N : ℝ → ℕ) (b : ℝ → ℕ)
    (hbase : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ a ∈ J L, shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L) a) ∧
      (∀ n ∈ (roundedFullPrimes θ L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
        ∀ a ∈ J L, (n:ℤ)+a ≠ 0))
    (hdata : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ L^2 ∧
      (∀ a ∈ J L, a ≠ 0 ∧ |a| ≤ D L) ∧
      Real.exp ((ρ+ρ)*L) ≤ (N L)*(N L) ∧ 0 < (roundedFullY θ L:ℝ) ∧
      (∀ p ∈ roundedFullPrimes θ L, p.Prime ∧ N L*N L < p) ∧
      b L < primorial (smallRadiusCutoff L) ∧
      (b L).Coprime (primorial (smallRadiusCutoff L)) ∧
      (J L).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀)
    (hNupper : ∀ᶠ L : ℝ in atTop, ((N L*N L:ℕ):ℝ) ≤ Real.exp (σ*L))
    (hMangoldt : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxMangoldtBlockError (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) q) / (roundedFullY θ L:ℝ)) *
      L^(2*((3*(M+M)+3)+1)+3+⌈((2:ℝ)^(M+M))^2⌉₊+1)) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ =>
      (∑ n ∈ (roundedFullPrimes θ L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
        Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) /
          ((roundedFullY θ L:ℝ) / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) -
      ∑ j ∈ Finset.range (M+1), conditionedClassMain M j w χ (J L) L) atTop (𝓝 0) := by
  have hσθ : σ' < θ := by linarith
  apply small_radius_moment_of_one_mangoldt_saving M w χ ρ r C₀ hρ hr hC₀ hw hwcompact hχ hcut hvanish
    J D roundedFullX (roundedFullY θ) N σ σ' hσ (roundedFullPrimes θ) b hbase hdata hNupper
  · simpa only [roundedFullX, roundedFullY, roundedFullPrimes] using
      rounded_full_block_moment_geometry σ' θ hσ' hσθ hθ
  · exact hmargin
  · exact Filter.Eventually.of_forall (fun L => rfl)
  · simpa only [roundedFullX, roundedFullY] using
      rounded_full_block_transfer_geometry σ' σ₁ θ τ hσ' hσσ hτ hτθ hθ
  · exact hMangoldt

#print axioms rounded_full_block_conditioned_second_moment
end PrimeShifts
