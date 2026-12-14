module
public import Goldbach.MarkedPointBound
public import Goldbach.MarkedUniformDiagonal
public import MomentMixedDiagonalAggregate
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory Set PrimeShifts
open scoped Topology SchwartzMap ContDiff

/-- Uniform actual marked diagonal correlation with its evaluated square coefficient. -/
theorem integer_marked_diagonal_point_bound (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M j : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (hbudget : (ρ+ρ)+(ρ+ρ) ≤ σ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (a : ℤ) (S : Finset ℤ) (hs : S.card = j), a ∉ S →
      ∀ (D : ℤ) (b : ℕ), b < primorial (smallRadiusCutoff L) →
      1 ≤ D → (D:ℝ) ≤ Real.exp L → (D:ℝ) ≤ L^4 →
      (∀ i, (Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (S.orderEmbOfFin hs))) i ≠ 0) →
      (∀ i, |(Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (S.orderEmbOfFin hs))) i| ≤ D) →
      let W := primorial (smallRadiusCutoff L)
      let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
      |integerFixedMarkedCorrelation M j j w χ G σ θ L b a S S - d^(j+1) *
        markedSquareCoefficient M j w χ G| ≤ d^(j+1) * ε := by
  classical
  obtain ⟨A,hzero,hdiag,hu⟩ := marked_integer_count_uniform_diagonal σ σ₁ θ τ hσ hσσ hστ
    hτ hτθ hθ M j w χ G ρ r hρ hr hw hwc hχ hcut hvanish hG hGc hGs hbudget
  intro ε hε
  filter_upwards [hu ε hε,eventually_gt_atTop (0:ℝ)] with L hL hLpos
  intro a S hs ha D b hb hD hDexp hDsq hnz hbound
  have hh := hL b (Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (S.orderEmbOfFin hs))) D
    hb hD hDexp hDsq hnz hbound
  have hinj : Function.Injective (S.orderEmbOfFin hs) := (S.orderEmbOfFin hs).injective
  have hne : ∀ i, (S.orderEmbOfFin hs) i ≠ a := by
    intro i h
    apply ha
    rw [← h]
    exact S.orderEmbOfFin_mem hs i
  have hz := hdiag a (S.orderEmbOfFin hs) hinj hne
  dsimp only at hh ⊢
  rw [hz] at hh
  have hcard : (shiftValues (Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (S.orderEmbOfFin hs)))).card = j+1 := by
    rw [marked_shiftValues_eq_insert_union a S S hs hs, Finset.union_self, Finset.card_insert_of_notMem ha, hs]
  rw [hcard, conditioned_scale_norm L (primorial (smallRadiusCutoff L)) (j+1) hLpos,
    conditioned_scale_eq_real] at hh
  simpa only [integerFixedMarkedCorrelation, dite_eq_left hs, markedSquareCoefficient,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using hh

#print axioms integer_marked_diagonal_point_bound
end GoldbachEvenClasses
