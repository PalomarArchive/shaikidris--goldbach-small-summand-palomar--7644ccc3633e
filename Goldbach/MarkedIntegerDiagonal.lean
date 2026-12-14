module
public import Goldbach.CountingDivisorMatch
public import MomentMarkedIntegrate
public import MomentMixedMultiplicity
public import CorrelationSimplexSupport
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory PrimeShifts
open scoped Topology SchwartzMap ContDiff

/-- One Fourier weight gives the conditioned integer four-block
correlation asymptotic for every admissible family of classes and shifts. -/
theorem marked_integer_count_with_diagonal (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M j : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0) (hbudget : (ρ+ρ)+(ρ+ρ) ≤ σ) :
    ∃ A : 𝓢((Fin ((1+1)+(j+j)) → ℝ), ℂ),
      (∀ (a : ℤ) (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = j),
        a ∉ S → a ∉ T → S ≠ T →
        (∫ y, A y * repeatedCoordinateKernel
          (Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht))) y) = 0) ∧
      (∀ (a : ℤ) (f : Fin j → ℤ), Function.Injective f → (∀ i, f i ≠ a) →
        (∫ y, A y * repeatedCoordinateKernel (Fin.append (fun _ : Fin (1+1) => a) (Fin.append f f)) y) =
          (((∫ x : ℝ in Set.Ioi (0:ℝ), (deriv G x)^2) *
            (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
              (lightTruncatedSimplexIntegrand M j w χ u +
                ∫ x in Set.Ici (0:ℝ), lightTruncatedSimplexIntegrand M (j+1) w χ (Fin.snoc u x))^2) : ℝ) : ℂ)) ∧
      ∀ (b : ℝ → ℕ) (h : ℝ → Fin ((1+1)+(j+j)) → ℤ) (D : ℝ → ℤ),
      (∀ᶠ L : ℝ in atTop, b L < primorial (smallRadiusCutoff L)) →
      (∀ᶠ L : ℝ in atTop,
        1 ≤ D L ∧ (D L : ℝ) ≤ Real.exp L ∧ (D L : ℝ) ≤ L^4 ∧
        (∀ i, h L i ≠ 0) ∧ (∀ i, |h L i| ≤ D L)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
        let W := primorial (smallRadiusCutoff L)
        let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
          (fun n => n % W = b L)
        let T := (boundedCorrelationTuples ((1+1)+(j+j)) ⌈Real.exp (σ*L)⌉₊).filter
          (fun d => ∀ i, (d i).Coprime W)
        let g := markedPairTest M j j w χ G L
        let B : ℂ := ((W : ℂ) / (Nat.totient W : ℂ)) ^ (shiftValues (h L)).card
        let scale : ℂ := (L:ℂ)^(-((shiftValues (h L)).card:ℤ))
        let main : ℂ := (scale*B) * ∫ y, A y * repeatedCoordinateKernel (h L) y
        |(∑ n ∈ P, ∑ d ∈ T.filter (fun d => correlationCompatible (h L) d n),
          divisorCoefficient g d) / (P.card:ℝ) - main.re| ≤ ‖scale*B‖ * ε := by
  classical
  obtain ⟨Fc,A,hFcs,hFcc,hrep,hFs,hFm,hzero,hdiag⟩ :=
    mixed_actual_weight_diagonal_square M j w χ G ρ r hρ hr hw hwc hχ hcut hvanish hG hGc hGs
  let Fr : EuclideanSpace ℝ (Fin ((1+1)+(j+j))) → ℝ := fun z => (Fc z).re
  have hFr : ContDiff ℝ ∞ Fr := Complex.reCLM.contDiff.comp hFcs
  have hFrc : HasCompactSupport Fr := by
    change HasCompactSupport (Complex.reCLM ∘ Fc)
    exact hFcc.comp_left rfl
  have hSupport : ∀ᶠ L : ℝ in atTop, ∀ d : Fin ((1+1)+(j+j)) → ℕ,
      ⌈Real.exp (σ*L)⌉₊ < (∏ i, d i) →
        Fc (WithLp.toLp 2 (fun i => Real.log (d i)/L)) = 0 := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    apply simplex_support_implies_product_cutoff Fc σ L ⌈Real.exp (σ*L)⌉₊ hL (Nat.le_ceil _)
    intro x hx hsum
    exact hFs x hx (lt_of_le_of_lt hbudget hsum)
  have hdiv : ∀ᶠ L : ℝ in atTop, ∀ d : Fin ((1+1)+(j+j)) → ℕ,
      (Fr (WithLp.toLp 2 (fun i => Real.log (d i)/L)) : ℂ) =
        Fc (WithLp.toLp 2 (fun i => Real.log (d i)/L)) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL d
    dsimp [Fr]
    rw [hFm L hL d]
    simp
  refine ⟨A, hzero, hdiag, ?_⟩
  intro b h D hb hshifts
  have hc := smooth_conditioned_counting_density_relative_divisor_match σ σ₁ θ τ hσ hσσ hστ
    hτ hτθ hθ ((1+1)+(j+j)) b h D Fr Fc A hrep hFr.continuous hFrc hFcc hFcs hdiv hb hSupport hshifts
  intro ε hε
  filter_upwards [hc ε hε,eventually_gt_atTop (0:ℝ)] with L hL hLpos
  have htest (d : Fin ((1+1)+(j+j)) → ℕ) :
      Fr (WithLp.toLp 2 (fun i => Real.log (d i)/L)) = markedPairTest M j j w χ G L d := by
    dsimp [Fr, markedPairTest]
    rw [hFm L hLpos d]
    simp
  dsimp only at hL ⊢
  simp only [htest] at hL
  exact hL

#print axioms marked_integer_count_with_diagonal
end GoldbachEvenClasses
