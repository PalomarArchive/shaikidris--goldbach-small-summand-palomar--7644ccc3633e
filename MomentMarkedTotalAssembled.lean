module
public import MomentMarkedTotalPartition
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped Topology SchwartzMap ContDiff

/-- Explicit uniform admissibility and savings for all marked off-diagonal
pairs at fixed dimensions. -/
noncomputable def markedTotalOffConditions (j k : ℕ) (ρ C₀ : ℝ)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ)
    (Y A z : ℝ → ℝ) (E : ℝ → ℕ → ℝ) (R : ℕ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ a ∈ J L,
      markedDimensionOffPairs ((J L).erase a) j k ⊆ ((J L).erase a).powerset.product ((J L).erase a).powerset ∧
      (∀ p ∈ markedDimensionOffPairs ((J L).erase a) j k, p.1.card = j ∧ p.2.card = k ∧ a ∉ p.1 ∧ a ∉ p.2 ∧ p.1 ≠ p.2) ∧
      (((J L).erase a).card : ℝ) ≤ C₀*L ∧ L ≤ z L ∧
      1 ≤ D L ∧ (D L : ℝ) ≤ Real.exp L ∧
      (∀ p ∈ markedDimensionOffPairs ((J L).erase a) j k, (∀ t, markedPairShift j k a p t ≠ 0) ∧ (∀ t, |markedPairShift j k a p t| ≤ D L)) ∧
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ (((N L)^4 : ℕ) : ℝ) ∧
      2 ≤ (N L)^4 ∧ 1 ≤ Real.log (((N L)^4 : ℕ) : ℝ) ∧ 0 < Y L ∧ 1 ≤ z L ∧
      Real.log (((N L)^4 : ℕ) : ℝ) ≤ z L ∧ 0 ≤ A L ∧ A L ≤ Y L*(z L)^R ∧
      (∀ q, 0 ≤ E L q) ∧ (∀ q ∈ squarefreeCorrelationModuli ((N L)^4), E L q ≤ A L/q) ∧
      (∑ q ∈ squarefreeCorrelationModuli ((N L)^4), E L q) ≤
        Y L / (z L)^(2*(j+k+2)+R+⌈((2:ℝ)^((1+1)+(j+k)))^2⌉₊) ∧
      (∀ p ∈ P L, p.Prime ∧ (N L)^4 < p) ∧
      (∀ q ∈ squarefreeCorrelationModuli ((N L)^4), ∀ c < q, c.Coprime q →
        |logPrimeResidue (P L) q c - Y L / q.totient| ≤ E L q)

/-- Explicit uniform admissibility and savings for marked diagonal terms. -/
noncomputable def markedTotalDiagConditions (j : ℕ) (ρ C₀ : ℝ)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ)
    (Y A z : ℝ → ℝ) (E : ℝ → ℕ → ℝ) (R : ℕ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ a ∈ J L,
      (((J L).erase a).card : ℝ) ≤ C₀*L ∧ L ≤ z L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ Real.exp L ∧
      (∀ S ∈ ((J L).erase a).powersetCard j, (∀ t, markedShift a (markedSubsetList j S) t ≠ 0) ∧
        (∀ t, |markedShift a (markedSubsetList j S) t| ≤ D L)) ∧
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ (((N L)^4 : ℕ) : ℝ) ∧
      2 ≤ (N L)^4 ∧ 1 ≤ Real.log (((N L)^4 : ℕ) : ℝ) ∧ 0 < Y L ∧ 1 ≤ z L ∧
      Real.log (((N L)^4 : ℕ) : ℝ) ≤ z L ∧ 0 ≤ A L ∧ A L ≤ Y L*(z L)^R ∧
      (∀ q, 0 ≤ E L q) ∧ (∀ q ∈ squarefreeCorrelationModuli ((N L)^4), E L q ≤ A L/q) ∧
      (∑ q ∈ squarefreeCorrelationModuli ((N L)^4), E L q) ≤
        Y L / (z L)^(2*(j+2)+R+⌈((2:ℝ)^((1+1)+(j+j)))^2⌉₊) ∧
      (∀ p ∈ P L, p.Prime ∧ (N L)^4 < p) ∧
      (∀ q ∈ squarefreeCorrelationModuli ((N L)^4), ∀ c < q, c.Coprime q →
        |logPrimeResidue (P L) q c - Y L / q.totient| ≤ E L q)

/-- For fixed cutoff, the total actual marked moment has the evaluated
(j+1)-weighted set-coefficient main term under explicit uniform conditions. -/
theorem marked_total_moment_of_uniform_conditions
    (M : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (C₀ K : ℝ) (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ)
    (Y A z : ℝ → ℝ) (E : ℝ → ℕ → ℝ) (R : ℕ) (target : ℝ → ℤ → ℕ → ℕ)
    (hbase : ∀ᶠ L : ℝ in atTop, 0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ d : ℕ, N L < d → G (Real.log d / L) = 0) ∧
      (∀ a ∈ J L, (∀ n ∈ P L, (n:ℤ)+a = (target L a n:ℤ)) ∧
        (∀ n ∈ P L, target L a n ≠ 0)))
    (hsize : ∀ᶠ L : ℝ in atTop, ((J L).card : ℝ) ≤ K*L)
    (hoff : ∀ j ≤ M, ∀ k ≤ M, markedTotalOffConditions j k ρ C₀ J D N P Y A z E R)
    (hdiag : ∀ j ≤ M, markedTotalDiagConditions j ρ C₀ J D N P Y A z E R) :
    Tendsto (fun L : ℝ =>
      (∑ a ∈ J L, (∑ n ∈ P L, Real.log n * ((fullPrimeMarker (target L a n) L G)^2 *
        (simplexDeletedWeight (N L) n M w χ L (J L) a)^2)) / Y L) -
      ∑ j ∈ Finset.range (M+1), (j+1 : ℝ) * ∑ T ∈ (J L).powersetCard (j+1),
        (markedSetWeight L T * (markedSquareCoefficient M j w χ G : ℂ)).re) atTop (𝓝 0) := by
  apply marked_total_moment_of_summed_errors M w χ G ρ J N P Y target hcut hbase
  · intro j hj k hk
    apply marked_offdiagonal_total_tendsto M j k w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs C₀ K hC₀ hK
      J (fun L a => markedDimensionOffPairs ((J L).erase a) j k) D N P Y A z E R hsize
    exact hoff j hj k hk
  · intro j hj
    have hh := marked_diagonal_total_error_tendsto M j w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs C₀ K hC₀ hK
      J D N P Y A z E R hsize (hdiag j hj)
    simpa only [markedMomentDimensionMain] using hh

#print axioms marked_total_moment_of_uniform_conditions
end PrimeShifts
