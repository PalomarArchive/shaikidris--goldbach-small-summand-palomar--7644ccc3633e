module
public import Goldbach.PairedPointBound
public import Goldbach.PairedUniformDiagonal
public import MomentConditionedDiagonalBound
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory Set PrimeShifts
open scoped Topology SchwartzMap ContDiff

/-- Uniform diagonal count with the canonical square-integral main term. -/
theorem integer_diagonal_subset_point_bound (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M j : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hvanish : ∀ x, x < r → w x = 0)
    (hbudget : ρ+ρ ≤ σ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (S : Finset ℤ) (hs : S.card = j) (D : ℤ) (b : ℕ),
      b < primorial (smallRadiusCutoff L) → 1 ≤ D → (D:ℝ) ≤ Real.exp L → (D:ℝ) ≤ L^4 →
      (∀ i, (Fin.append (S.orderEmbOfFin hs) (S.orderEmbOfFin hs)) i ≠ 0) →
      (∀ i, |(Fin.append (S.orderEmbOfFin hs) (S.orderEmbOfFin hs)) i| ≤ D) →
      let W := primorial (smallRadiusCutoff L)
      let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
      |integerFixedPairedCorrelation M j j w χ σ θ L b S S - d^j *
        (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
          (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ)| ≤ d^j * ε := by
  classical
  obtain ⟨A,hl,hright,Fc,hcsmooth,hrep,horth,hclass,hu⟩ :=
    paired_simplex_conditioned_integer_count_uniform_diagonal σ σ₁ θ τ hσ hσσ hστ
      hτ hτθ hθ M j w χ ρ r hρ hr hw hwc hχ hcut hvanish hbudget
  intro ε hε
  filter_upwards [hu ε hε,eventually_gt_atTop (0:ℝ)] with L hL hLpos
  intro S hs D b hb hD hDexp hDsq hnz hbound
  have hh := hL b (Fin.append (S.orderEmbOfFin hs) (S.orderEmbOfFin hs)) D
    hb hD hDexp hDsq hnz hbound
  have hz := hclass S S hs hs
  simp only [if_true] at hz
  dsimp only at hh ⊢
  rw [hz] at hh
  have hcard : (shiftValues (Fin.append (S.orderEmbOfFin hs) (S.orderEmbOfFin hs))).card = j := by
    rw [paired_shiftValues_eq_union S S hs hs, Finset.union_self, hs]
  rw [hcard, conditioned_scale_norm L (primorial (smallRadiusCutoff L)) j hLpos,
    conditioned_scale_eq_real] at hh
  simpa only [integerFixedPairedCorrelation, dite_eq_left hs,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using hh

#print axioms integer_diagonal_subset_point_bound
end GoldbachEvenClasses
