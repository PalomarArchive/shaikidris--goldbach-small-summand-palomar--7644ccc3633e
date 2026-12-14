module
public import MomentMarkedEqualBlockLimit
public import MomentMarkedOffBlockLimit
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped Topology SchwartzMap ContDiff

/-- Eventual admissibility for an unequal-dimension marked block. -/
noncomputable def markedUnequalAdmissible (j k : ℕ) (ρ C₀ : ℝ)
    (J : ℝ → Finset ℤ) (a : ℤ) (D : ℝ → ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ)
    (Y A z : ℝ → ℝ) (E : ℝ → ℕ → ℝ) (R : ℕ) (L : ℝ) : Prop :=
      a ∉ J L ∧ ((J L).card : ℝ) ≤ C₀*L ∧ L ≤ z L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ Real.exp L ∧
      (∀ p ∈ dimensionPairFamily (J L) j k,
        (∀ t, markedPairShift j k a p t ≠ 0) ∧ (∀ t, |markedPairShift j k a p t| ≤ D L)) ∧
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ (((N L)^4 : ℕ) : ℝ) ∧
      2 ≤ (N L)^4 ∧ 1 ≤ Real.log (((N L)^4 : ℕ) : ℝ) ∧ 0 < Y L ∧ 1 ≤ z L ∧
      Real.log (((N L)^4 : ℕ) : ℝ) ≤ z L ∧ 0 ≤ A L ∧ A L ≤ Y L*(z L)^R ∧
      (∀ q, 0 ≤ E L q) ∧ (∀ q ∈ squarefreeCorrelationModuli ((N L)^4), E L q ≤ A L/q) ∧
      (∑ q ∈ squarefreeCorrelationModuli ((N L)^4), E L q) ≤
        Y L / (z L)^(2*(j+k+1)+R+⌈((2:ℝ)^((1+1)+(j+k)))^2⌉₊) ∧
      (∀ p ∈ P L, p.Prime ∧ (N L)^4 < p) ∧
      (∀ q ∈ squarefreeCorrelationModuli ((N L)^4), ∀ c < q, c.Coprime q →
        |logPrimeResidue (P L) q c - Y L / q.totient| ≤ E L q)

/-- Eventual admissibility for an equal-dimension marked block. -/
noncomputable def markedEqualAdmissible (j : ℕ) (ρ C₀ : ℝ)
    (J : ℝ → Finset ℤ) (a : ℤ) (D : ℝ → ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ)
    (Y A z : ℝ → ℝ) (E : ℝ → ℕ → ℝ) (R : ℕ) (L : ℝ) : Prop :=
      a ∉ J L ∧ ((J L).card : ℝ) ≤ C₀*L ∧ L ≤ z L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ Real.exp L ∧
      (∀ S ∈ (J L).powersetCard j, (∀ t, markedShift a (markedSubsetList j S) t ≠ 0) ∧
        (∀ t, |markedShift a (markedSubsetList j S) t| ≤ D L)) ∧
      (∀ p ∈ markedEqualDimensionOffPairs (J L) j,
        (∀ t, markedPairShift j j a p t ≠ 0) ∧ (∀ t, |markedPairShift j j a p t| ≤ D L)) ∧
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ (((N L)^4 : ℕ) : ℝ) ∧
      2 ≤ (N L)^4 ∧ 1 ≤ Real.log (((N L)^4 : ℕ) : ℝ) ∧ 0 < Y L ∧ 1 ≤ z L ∧
      Real.log (((N L)^4 : ℕ) : ℝ) ≤ z L ∧ 0 ≤ A L ∧ A L ≤ Y L*(z L)^R ∧
      (∀ q, 0 ≤ E L q) ∧ (∀ q ∈ squarefreeCorrelationModuli ((N L)^4), E L q ≤ A L/q) ∧
      (∑ q ∈ squarefreeCorrelationModuli ((N L)^4), E L q) ≤
        Y L / (z L)^(2*(j+j+1)+R+⌈((2:ℝ)^((1+1)+(j+j)))^2⌉₊) ∧
      (∑ q ∈ squarefreeCorrelationModuli ((N L)^4), E L q) ≤
        Y L / (z L)^(2*(j+1)+R+⌈((2:ℝ)^((1+1)+(j+j)))^2⌉₊) ∧
      (∀ p ∈ P L, p.Prime ∧ (N L)^4 < p) ∧
      (∀ q ∈ squarefreeCorrelationModuli ((N L)^4), ∀ c < q, c.Coprime q →
        |logPrimeResidue (P L) q c - Y L / q.totient| ≤ E L q)

/-- The actual fixed-cutoff marked mixed moment has the evaluated sum of
main coefficients when the displayed block admissibility conditions hold. -/
theorem normalized_marked_moment_of_admissible_blocks
    (M : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀) (a : ℤ)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ)
    (Y A z : ℝ → ℝ) (E : ℝ → ℕ → ℝ) (R : ℕ) (target : ℝ → ℕ → ℕ)
    (hbase : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ n ∈ P L, (n:ℤ)+a = (target L n:ℤ)) ∧
      (∀ n ∈ P L, target L n ≠ 0) ∧
      (∀ d : ℕ, N L < d → G (Real.log d / L) = 0))
    (hdiag : ∀ j ≤ M, ∀ᶠ L : ℝ in atTop, markedEqualAdmissible j ρ C₀ J a D N P Y A z E R L)
    (hoff : ∀ j ≤ M, ∀ k ≤ M, j ≠ k → ∀ᶠ L : ℝ in atTop,
      markedUnequalAdmissible j k ρ C₀ J a D N P Y A z E R L) :
    Tendsto (fun L : ℝ =>
      (∑ n ∈ P L, Real.log n * ((fullPrimeMarker (target L n) L G)^2 *
        (simplexDeletedWeight (N L) n M w χ L (J L) a)^2)) / Y L -
      ∑ j ∈ Finset.range (M+1), markedMomentDimensionMain M j w χ G (J L) a L) atTop (𝓝 0) := by
  apply normalized_marked_moment_of_dimension_limits M w χ G ρ a J N P Y target hcut hbase
  · intro j hj
    apply marked_equal_dimension_block_tendsto M j w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs C₀ hC₀
      J (fun _ => a) D N P Y A z E R
    simpa only [markedEqualAdmissible] using hdiag j hj
  · intro j hj k hk hjk
    apply marked_unequal_dimension_block_tendsto M j k w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs C₀ hC₀ hjk
      J (fun _ => a) D N P Y A z E R
    simpa only [markedUnequalAdmissible] using hoff j hj k hk hjk

#print axioms normalized_marked_moment_of_admissible_blocks
end PrimeShifts
