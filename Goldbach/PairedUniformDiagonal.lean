module
public import Goldbach.PairedUniformFull
public import Goldbach.PairedKernelClassification
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory Set PrimeShifts
open scoped Topology SchwartzMap ContDiff

theorem paired_simplex_conditioned_integer_count_uniform_diagonal (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M j : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hvanish : ∀ x, x < r → w x = 0)
    (hbudget : ρ+ρ ≤ σ) :
    ∃ A : 𝓢((Fin (j+j) → ℝ), ℂ),
      (∀ (v : Fin (j+j) → ℝ) (i : Fin j), (∀ q, 0 ≤ v q) → v (Fin.castAdd j i) = 0 →
        (∫ y, (coordinateModulation v y * A y) * (1 + Complex.I * (y (Fin.castAdd j i) : ℂ))) = 0) ∧
      (∀ (v : Fin (j+j) → ℝ) (i : Fin j), (∀ q, 0 ≤ v q) → v (Fin.natAdd j i) = 0 →
        (∫ y, (coordinateModulation v y * A y) * (1 + Complex.I * (y (Fin.natAdd j i) : ℂ))) = 0) ∧
      ∃ Fc : EuclideanSpace ℝ (Fin (j+j)) → ℂ,
      ContDiff ℝ ∞ Fc ∧ CorrelationDampedRep Fc A ∧
      (∀ v : Fin (j+j) → ℝ, (∀ q, 0 ≤ v q) → Fc (WithLp.toLp 2 v) =
        ((∫ u : Fin j → ℝ, if ∀ q, v (Fin.castAdd j q) ≤ u q then
          lightTruncatedSimplexIntegrand M j w χ u else 0) : ℂ) *
        ((∫ u : Fin j → ℝ, if ∀ q, v (Fin.natAdd j q) ≤ u q then
          lightTruncatedSimplexIntegrand M j w χ u else 0) : ℂ)) ∧
      (∀ (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = j),
        (∫ y, A y * repeatedCoordinateKernel
          (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) y) =
        if S = T then
          ((∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
            (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ) : ℂ)
        else 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (b : ℕ) (h : Fin (j+j) → ℤ) (D : ℤ),
      b < primorial (smallRadiusCutoff L) →
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (D : ℝ) ≤ L^4 →
      (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
        let W := primorial (smallRadiusCutoff L)
        let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
          (fun n => n % W = b)
        let T := (boundedCorrelationTuples (j+j) ⌈Real.exp (σ*L)⌉₊).filter
          (fun d => ∀ i, (d i).Coprime W)
        let g := fun d : Fin (j+j) → ℕ =>
          truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd j i)) *
          truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.natAdd j i))
        let B : ℂ := ((W : ℂ) / (Nat.totient W : ℂ)) ^ (shiftValues h).card
        let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
        let main : ℂ := (scale*B) * ∫ y, A y * repeatedCoordinateKernel h y
        |(∑ n ∈ P, ∑ d ∈ T.filter (fun d => correlationCompatible h d n),
          divisorCoefficient g d) / (P.card:ℝ) - main.re| ≤ ‖scale*B‖ * ε := by
  obtain ⟨A,hl,hright,Fc,hcsmooth,hrep,horth,hu⟩ :=
    paired_simplex_conditioned_integer_count_uniform_full σ σ₁ θ τ hσ hσσ hστ
      hτ hτθ hθ M j j w χ ρ r hρ hr hw hwc hχ hcut hvanish hbudget
  refine ⟨A,hl,hright,Fc,hcsmooth,hrep,horth,?_,hu⟩
  exact paired_kernel_ordered_subset_classification M j w χ ρ r hw hwc hχ hcut hvanish
    Fc A hcsmooth hrep horth hl hright

#print axioms paired_simplex_conditioned_integer_count_uniform_diagonal
end GoldbachEvenClasses
