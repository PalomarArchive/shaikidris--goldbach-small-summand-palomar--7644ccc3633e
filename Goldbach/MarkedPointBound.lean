module
public import Goldbach.MarkedUniformCancellation
public import MomentConditionedMarkedScale
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory Set PrimeShifts
open scoped Topology SchwartzMap ContDiff

/-- The actual integer marked correlation, extended by zero when dimensions differ. -/
noncomputable def integerFixedMarkedCorrelation (M j k : ℕ) (w χ G : ℝ → ℝ)
    (σ θ L : ℝ) (b : ℕ) (a : ℤ) (S T : Finset ℤ) : ℝ := by
  classical
  exact if hs : S.card = j then if ht : T.card = k then
    let W := primorial (smallRadiusCutoff L)
    let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter (fun n => n % W = b)
    let Q := (boundedCorrelationTuples ((1+1)+(j+k)) ⌈Real.exp (σ*L)⌉₊).filter (fun d => ∀ i, (d i).Coprime W)
    let h := Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht))
    let g := markedPairTest M j k w χ G L
    (∑ n ∈ P, ∑ d ∈ Q.filter (fun d => correlationCompatible h d n), divisorCoefficient g d) / (P.card:ℝ)
  else 0 else 0

/-- Off-diagonal marked integer correlations have uniform relative error with
one class-density factor for the marker and one per distinct subset shift. -/
theorem integer_unequal_marked_point_bound (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M j k : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (hbudget : (ρ+ρ)+(ρ+ρ) ≤ σ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (a : ℤ) (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = k),
      a ∉ S → a ∉ T → S ≠ T →
      ∀ (D : ℤ) (b : ℕ), b < primorial (smallRadiusCutoff L) →
      1 ≤ D → (D:ℝ) ≤ Real.exp L → (D:ℝ) ≤ L^4 →
      (∀ i, (Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht))) i ≠ 0) →
      (∀ i, |(Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht))) i| ≤ D) →
      let W := primorial (smallRadiusCutoff L)
      let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
      |integerFixedMarkedCorrelation M j k w χ G σ θ L b a S T| ≤ d * d^((S ∪ T).card) * ε := by
  classical
  obtain ⟨A,hzero,hu⟩ := marked_integer_count_uniform_cancellation σ σ₁ θ τ hσ hσσ hστ
    hτ hτθ hθ M j k w χ G ρ r hρ hr hw hwc hχ hcut hvanish hG hGc hGs hbudget
  intro ε hε
  filter_upwards [hu ε hε, eventually_gt_atTop (0:ℝ)] with L hL hLpos
  intro a S T hs ht haS haT hne D b hb hD hDexp hDsq hnz hbound
  have hh := hL b (Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht))) D
    hb hD hDexp hDsq hnz hbound
  have hz := hzero a S T hs ht haS haT hne
  dsimp only at hh ⊢
  rw [hz, mul_zero, Complex.zero_re, sub_zero] at hh
  rw [conditioned_marked_scale L (primorial (smallRadiusCutoff L)) a S T hs ht haS haT hLpos] at hh
  simpa only [integerFixedMarkedCorrelation, dite_eq_left hs, dite_eq_left ht] using hh

#print axioms integer_unequal_marked_point_bound
end GoldbachEvenClasses
