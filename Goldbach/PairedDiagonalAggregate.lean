module
public import Goldbach.PairedDiagonalBound
public import MomentConditionedDiagonalBound
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory Set PrimeShifts
open scoped Topology SchwartzMap ContDiff

/-- The diagonal integer correlations sum to the binomial coefficient times
the class-density power and the canonical square integral. -/
theorem integer_diagonal_sum_bound (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M j : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hvanish : ∀ x, x < r → w x = 0)
    (hbudget : ρ+ρ ≤ σ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (D : ℤ) (b : ℕ),
      b < primorial (smallRadiusCutoff L) → 1 ≤ D → (D:ℝ) ≤ Real.exp L → (D:ℝ) ≤ L^4 →
      (∀ a ∈ J, a ≠ 0) → (∀ a ∈ J, |a| ≤ D) →
      let W := primorial (smallRadiusCutoff L)
      let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
      |(∑ S ∈ J.powersetCard j, integerFixedPairedCorrelation M j j w χ σ θ L b S S) -
        ((J.card.choose j:ℕ):ℝ) * d^j *
          (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
            (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ)| ≤
        ((J.card.choose j:ℕ):ℝ) * d^j * ε := by
  classical
  have hpoint := integer_diagonal_subset_point_bound σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
    M j w χ ρ r hρ hr hw hwc hχ hcut hvanish hbudget
  intro ε hε
  filter_upwards [hpoint ε hε] with L hL
  intro J D b hb hD hDexp hDsq hnz hbound
  let W := primorial (smallRadiusCutoff L)
  let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
  let q : ℝ := ∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
    (lightTruncatedSimplexIntegrand M j w χ u)^2
  have hpoint' : ∀ S ∈ J.powersetCard j,
      |integerFixedPairedCorrelation M j j w χ σ θ L b S S - d^j*q| ≤ d^j*ε := by
    intro S hS
    obtain ⟨hSJ,hs⟩ := Finset.mem_powersetCard.mp hS
    obtain ⟨hnz',hbound'⟩ := appended_subset_shifts_bounded J S S D hs hs hSJ hSJ hnz hbound
    exact hL S hs D b hb hD hDexp hDsq hnz' hbound'
  have hsum := Finset.abs_sum_le_sum_abs (s := J.powersetCard j)
    (f := fun S => integerFixedPairedCorrelation M j j w χ σ θ L b S S - d^j*q)
  have hmajor : (∑ S ∈ J.powersetCard j,
      |integerFixedPairedCorrelation M j j w χ σ θ L b S S - d^j*q|) ≤
      ∑ _S ∈ J.powersetCard j, (d^j*ε) := Finset.sum_le_sum hpoint'
  have hresult := hsum.trans hmajor
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_powersetCard] at hresult
  dsimp [W,d,q] at *
  convert hresult using 1 <;> ring

#print axioms integer_diagonal_sum_bound
end GoldbachEvenClasses
