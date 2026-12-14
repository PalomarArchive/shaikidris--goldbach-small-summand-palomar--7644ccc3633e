module
public import Goldbach.FourBlockCounting
public import Goldbach.UniformSelection
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory PrimeShifts
open scoped Topology SchwartzMap ContDiff

/-- A single threshold controls all four-block shift tuples, radii, and
source classes for the same fixed test. -/
theorem four_block_integer_count_uniform (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M j k l m : ℕ) (w χ : ℝ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hbudget : (ρ+ρ)+(ρ+ρ) ≤ σ) :
    ∃ A : 𝓢((Fin ((j+k)+(l+m)) → ℝ), ℂ),
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (b : ℕ) (h : Fin ((j+k)+(l+m)) → ℤ) (D : ℤ),
      b < primorial (smallRadiusCutoff L) →
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (D : ℝ) ≤ L^4 →
      (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
        let W := primorial (smallRadiusCutoff L)
        let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
          (fun n => n % W = b)
        let T := (boundedCorrelationTuples ((j+k)+(l+m)) ⌈Real.exp (σ*L)⌉₊).filter
          (fun d => ∀ i, (d i).Coprime W)
        let g := correlationPairTest
          (correlationPairTest (truncatedCumulativeSimplexTest M w χ L j)
            (truncatedCumulativeSimplexTest M w χ L k))
          (correlationPairTest (truncatedCumulativeSimplexTest M w χ L l)
            (truncatedCumulativeSimplexTest M w χ L m))
        let B : ℂ := ((W : ℂ) / (Nat.totient W : ℂ)) ^ (shiftValues h).card
        let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
        let main : ℂ := (scale*B) * ∫ y, A y * repeatedCoordinateKernel h y
        |(∑ n ∈ P, ∑ d ∈ T.filter (fun d => correlationCompatible h d n),
          divisorCoefficient g d) / (P.card:ℝ) - main.re| ≤ ‖scale*B‖ * ε := by
  classical
  obtain ⟨A,hall⟩ := four_block_integer_count_all_families σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
    M j k l m w χ ρ hρ hw hwc hχ hcut hbudget
  refine ⟨A,?_⟩
  intro ε hε
  let Choice := ℕ × (Fin ((j+k)+(l+m)) → ℤ) × ℤ
  let admissible : ℝ → Choice → Prop := fun L x =>
    x.1 < primorial (smallRadiusCutoff L) ∧
    1 ≤ x.2.2 ∧ (x.2.2 : ℝ) ≤ Real.exp L ∧ (x.2.2 : ℝ) ≤ L^4 ∧
    (∀ i, x.2.1 i ≠ 0) ∧ (∀ i, |x.2.1 i| ≤ x.2.2)
  let good : ℝ → Choice → Prop := fun L x =>
    let W := primorial (smallRadiusCutoff L)
    let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
      (fun n => n % W = x.1)
    let T := (boundedCorrelationTuples ((j+k)+(l+m)) ⌈Real.exp (σ*L)⌉₊).filter
      (fun d => ∀ i, (d i).Coprime W)
    let g := correlationPairTest
      (correlationPairTest (truncatedCumulativeSimplexTest M w χ L j)
        (truncatedCumulativeSimplexTest M w χ L k))
      (correlationPairTest (truncatedCumulativeSimplexTest M w χ L l)
        (truncatedCumulativeSimplexTest M w χ L m))
    let B : ℂ := ((W : ℂ) / (Nat.totient W : ℂ)) ^ (shiftValues x.2.1).card
    let scale : ℂ := (L:ℂ)^(-((shiftValues x.2.1).card:ℤ))
    let main : ℂ := (scale*B) * ∫ y, A y * repeatedCoordinateKernel x.2.1 y
    |(∑ n ∈ P, ∑ d ∈ T.filter (fun d => correlationCompatible x.2.1 d n),
      divisorCoefficient g d) / (P.card:ℝ) - main.re| ≤ ‖scale*B‖ * ε
  let fallback : ℝ → Choice := fun _ => (0, (fun _ => 1), 1)
  have hfallback : ∀ᶠ L : ℝ in atTop, admissible L (fallback L) := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    have hexp : (1:ℝ) ≤ Real.exp L := by
      have he := Real.add_one_le_exp L
      linarith
    have hpow : (1:ℝ) ≤ L^4 := by nlinarith [sq_nonneg (L^2-1)]
    dsimp [admissible,fallback]
    exact ⟨primorial_pos _, by norm_num, by exact_mod_cast hexp,
      by exact_mod_cast hpow, by simp, by simp⟩
  have hselect : ∀ f : ℝ → Choice,
      (∀ᶠ L : ℝ in atTop, admissible L (f L)) → ∀ᶠ L : ℝ in atTop, good L (f L) := by
    intro f hf
    have hb : ∀ᶠ L : ℝ in atTop, (f L).1 < primorial (smallRadiusCutoff L) := by
      filter_upwards [hf] with L hL
      exact hL.1
    have hh : ∀ᶠ L : ℝ in atTop,
      1 ≤ (f L).2.2 ∧ ((f L).2.2 : ℝ) ≤ Real.exp L ∧ ((f L).2.2 : ℝ) ≤ L^4 ∧
      (∀ i, (f L).2.1 i ≠ 0) ∧ (∀ i, |(f L).2.1 i| ≤ (f L).2.2) := by
      filter_upwards [hf] with L hL
      exact hL.2
    exact hall (fun L => (f L).1) (fun L => (f L).2.1) (fun L => (f L).2.2) hb hh ε hε
  have hu := eventually_uniform_of_eventually_eligible_selections atTop admissible good fallback hfallback hselect
  filter_upwards [hu] with L hL
  intro b h D hb hD hDexp hDpow hnz hbound
  exact hL (b,h,D) ⟨hb,hD,hDexp,hDpow,hnz,hbound⟩

#print axioms four_block_integer_count_uniform
end GoldbachEvenClasses
