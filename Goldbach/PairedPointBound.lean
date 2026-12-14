module
public import Goldbach.PairedUniformFull
public import MomentConditionedPointBound
public import MomentSubsetOffDiagonal
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory Set PrimeShifts
open scoped Topology SchwartzMap ContDiff

/-- The actual integer-block paired correlation, extended by zero for wrong
subset dimensions. -/
noncomputable def integerFixedPairedCorrelation (M j k : ℕ) (w χ : ℝ → ℝ)
    (σ θ L : ℝ) (b : ℕ) (S T : Finset ℤ) : ℝ := by
  classical
  exact if hs : S.card = j then if ht : T.card = k then
    let W := primorial (smallRadiusCutoff L)
    let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter (fun n => n % W = b)
    let Q := (boundedCorrelationTuples (j+k) ⌈Real.exp (σ*L)⌉₊).filter (fun d => ∀ i, (d i).Coprime W)
    let h := Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)
    let g := fun d : Fin (j+k) → ℕ =>
      truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd k i)) *
      truncatedCumulativeSimplexTest M w χ L k (fun i => d (Fin.natAdd j i))
    (∑ n ∈ P, ∑ d ∈ Q.filter (fun d => correlationCompatible h d n), divisorCoefficient g d) / (P.card:ℝ)
  else 0 else 0

/-- Unequal paired subsets have uniformly vanishing relative actual integer
correlation, scaled by the number of distinct offsets in their union. -/
theorem integer_unequal_subset_point_bound (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M j k : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hvanish : ∀ x, x < r → w x = 0)
    (hbudget : ρ+ρ ≤ σ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = k), S ≠ T →
      ∀ (D : ℤ) (b : ℕ), b < primorial (smallRadiusCutoff L) →
      1 ≤ D → (D:ℝ) ≤ Real.exp L → (D:ℝ) ≤ L^4 →
      (∀ i, (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i ≠ 0) →
      (∀ i, |(Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i| ≤ D) →
      let W := primorial (smallRadiusCutoff L)
      |integerFixedPairedCorrelation M j k w χ σ θ L b S T| ≤
        (((W:ℝ)/(Nat.totient W:ℝ))/L)^((S ∪ T).card) * ε := by
  classical
  obtain ⟨A,hl,hright,Fc,hcsmooth,hrep,horth,hu⟩ :=
    paired_simplex_conditioned_integer_count_uniform_full σ σ₁ θ τ hσ hσσ hστ
      hτ hτθ hθ M j k w χ ρ r hρ hr hw hwc hχ hcut hvanish hbudget
  intro ε hε
  filter_upwards [hu ε hε, eventually_gt_atTop (0:ℝ)] with L hL hLpos
  intro S T hs ht hne D b hb hD hDexp hDsq hnz hbound
  have hh := hL b (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) D
    hb hD hDexp hDsq hnz hbound
  have hz := ordered_subsets_kernel_zero A S T hs ht hne hl hright
  dsimp only at hh ⊢
  rw [hz, mul_zero, Complex.zero_re, sub_zero] at hh
  rw [paired_shiftValues_eq_union S T hs ht,
    conditioned_scale_norm L (primorial (smallRadiusCutoff L)) _ hLpos] at hh
  simpa only [integerFixedPairedCorrelation, dite_eq_left hs, dite_eq_left ht] using hh

#print axioms integer_unequal_subset_point_bound
end GoldbachEvenClasses
