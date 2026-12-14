module
public import Goldbach.MarkedDiagonalBound
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory Set PrimeShifts
open scoped Topology SchwartzMap ContDiff

/-- Diagonal marked integer correlations over all fixed-size subsets have
binomial main term and a uniformly summed relative error. -/
theorem integer_marked_diagonal_sum_bound (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M j : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (hbudget : (ρ+ρ)+(ρ+ρ) ≤ σ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (a : ℤ) (J : Finset ℤ) (D : ℤ) (b : ℕ), a ∉ J →
      b < primorial (smallRadiusCutoff L) → 1 ≤ D → (D:ℝ) ≤ Real.exp L → (D:ℝ) ≤ L^4 →
      (∀ (S : Finset ℤ) (hs : S.card = j), S ∈ J.powersetCard j →
        (∀ i, (Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (S.orderEmbOfFin hs))) i ≠ 0) ∧
        (∀ i, |(Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (S.orderEmbOfFin hs))) i| ≤ D)) →
      let W := primorial (smallRadiusCutoff L)
      let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
      |(∑ S ∈ J.powersetCard j, integerFixedMarkedCorrelation M j j w χ G σ θ L b a S S) -
        ((J.card.choose j:ℕ):ℝ) * d^(j+1) * markedSquareCoefficient M j w χ G| ≤
        ((J.card.choose j:ℕ):ℝ) * d^(j+1) * ε := by
  classical
  have hpoint := integer_marked_diagonal_point_bound σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
    M j w χ G ρ r hρ hr hw hwc hχ hcut hvanish hG hGc hGs hbudget
  intro ε hε
  filter_upwards [hpoint ε hε] with L hL
  intro a J D b haJ hb hD hDexp hDsq hshift
  let W := primorial (smallRadiusCutoff L)
  let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
  let q : ℝ := markedSquareCoefficient M j w χ G
  have hpoint' : ∀ S ∈ J.powersetCard j,
      |integerFixedMarkedCorrelation M j j w χ G σ θ L b a S S - d^(j+1)*q| ≤ d^(j+1)*ε := by
    intro S hS
    obtain ⟨hSJ,hs⟩ := Finset.mem_powersetCard.mp hS
    have haS : a ∉ S := fun ha => haJ (hSJ ha)
    obtain ⟨hnz,hbound⟩ := hshift S hs hS
    exact hL a S hs haS D b hb hD hDexp hDsq hnz hbound
  have hsum := Finset.abs_sum_le_sum_abs (s := J.powersetCard j)
    (f := fun S => integerFixedMarkedCorrelation M j j w χ G σ θ L b a S S - d^(j+1)*q)
  have hmajor : (∑ S ∈ J.powersetCard j,
      |integerFixedMarkedCorrelation M j j w χ G σ θ L b a S S - d^(j+1)*q|) ≤
      ∑ _S ∈ J.powersetCard j, (d^(j+1)*ε) := Finset.sum_le_sum hpoint'
  have hresult := hsum.trans hmajor
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_powersetCard] at hresult
  dsimp [W,d,q] at *
  convert hresult using 1 <;> ring

#print axioms integer_marked_diagonal_sum_bound
end GoldbachEvenClasses
