module
public import Goldbach.MarkedDimensionSplit
public import Goldbach.MarkedOffAggregate
public import Goldbach.MarkedDiagonalAggregate
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory Set PrimeShifts
open scoped ContDiff SchwartzMap Topology

/-- The diagonal and off-diagonal marked blocks satisfy uniform error bounds,
including the marker-density factor, for all admissible shifts. -/
theorem integer_marked_block_bounds (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M j k : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (hbudget : (ρ+ρ)+(ρ+ρ) ≤ σ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (a : ℤ) (J : Finset ℤ) (D : ℤ) (b : ℕ), a ∉ J →
      b < primorial (smallRadiusCutoff L) → 1 ≤ D → (D:ℝ) ≤ Real.exp L → (D:ℝ) ≤ L^4 →
      (∀ (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = k), S ⊆ J → T ⊆ J →
        (∀ i, (Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht))) i ≠ 0) ∧
        (∀ i, |(Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht))) i| ≤ D)) →
      (∀ (S : Finset ℤ) (hs : S.card = j), S ⊆ J →
        (∀ i, (Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (S.orderEmbOfFin hs))) i ≠ 0) ∧
        (∀ i, |(Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (S.orderEmbOfFin hs))) i| ≤ D)) →
      let W := primorial (smallRadiusCutoff L)
      let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
      |integerMarkedOffBlock M j k w χ G J σ θ L b a| ≤
        (d * ε) * ∑ t ∈ Finset.range (j+k+1), (4*(J.card:ℝ)*d)^t ∧
      |integerMarkedDiagBlock M j w χ G J σ θ L b a -
        ((J.card.choose j:ℕ):ℝ) * d^(j+1) * markedSquareCoefficient M j w χ G| ≤
        ((J.card.choose j:ℕ):ℝ) * d^(j+1) * ε := by
  classical
  have hoff := integer_marked_offdiagonal_sum_bound σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
    M j k w χ G ρ r hρ hr hw hwc hχ hcut hvanish hG hGc hGs hbudget
  have hdiag := integer_marked_diagonal_sum_bound σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
    M j w χ G ρ r hρ hr hw hwc hχ hcut hvanish hG hGc hGs hbudget
  intro ε hε
  filter_upwards [hoff ε hε,hdiag ε hε] with L ho hd
  intro a J D b haJ hb hD hDexp hDsq hshift hshiftD
  let Q := ((J.powerset.filter (fun S => S.card = j)).product
    (J.powerset.filter (fun T => T.card = k))).filter (fun p => p.1 ≠ p.2)
  have hQ : Q ⊆ J.powerset.product J.powerset := by
    intro p hp
    have ⟨hs,ht⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hs).1,(Finset.mem_filter.mp ht).1⟩
  have hdim : ∀ p ∈ Q, p.1.card = j ∧ p.2.card = k ∧ p.1 ≠ p.2 := by
    intro p hp
    have ⟨hp',hne⟩ := Finset.mem_filter.mp hp
    have ⟨hs,ht⟩ := Finset.mem_product.mp hp'
    exact ⟨(Finset.mem_filter.mp hs).2,(Finset.mem_filter.mp ht).2,hne⟩
  have hsh : ∀ (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = k), (S,T) ∈ Q →
      (∀ i, (Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht))) i ≠ 0) ∧
      (∀ i, |(Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht))) i| ≤ D) := by
    intro S T hs ht hp
    have ⟨hS,hT⟩ := Finset.mem_product.mp (hQ hp)
    exact hshift S T hs ht (Finset.mem_powerset.mp hS) (Finset.mem_powerset.mp hT)
  have hsd : ∀ (S : Finset ℤ) (hs : S.card = j), S ∈ J.powersetCard j →
      (∀ i, (Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (S.orderEmbOfFin hs))) i ≠ 0) ∧
      (∀ i, |(Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (S.orderEmbOfFin hs))) i| ≤ D) := by
    intro S hs hS
    exact hshiftD S hs (Finset.mem_powersetCard.mp hS).1
  constructor
  · simpa only [integerMarkedOffBlock,Q] using ho a J Q D b haJ hQ hdim hb hD hDexp hDsq hsh
  · simpa only [integerMarkedDiagBlock] using hd a J D b haJ hb hD hDexp hDsq hsd

#print axioms integer_marked_block_bounds
end GoldbachEvenClasses
