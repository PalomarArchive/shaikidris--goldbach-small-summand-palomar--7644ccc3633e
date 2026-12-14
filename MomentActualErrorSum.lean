module
public import MomentUnionBounded
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped SchwartzMap ContDiff Topology

/-- The paired correlation for fixed dimensions, extended by zero outside
those dimensions so it can be summed over a common family of subsets. -/
noncomputable def fixedDimensionCorrelation (M j k : ℕ) (w χ : ℝ → ℝ)
    (L : ℝ) (N : ℕ) (P : Finset ℕ) (Y : ℝ) (p : Finset ℤ × Finset ℤ) : ℝ := by
  classical
  exact if hs : p.1.card = j then
    if ht : p.2.card = k then
      divisorCorrelation P (boundedCorrelationTuples (j+k) N)
        (Fin.append (p.1.orderEmbOfFin hs) (p.2.orderEmbOfFin ht))
        (fun d => truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd k i)) *
          truncatedCumulativeSimplexTest M w χ L k (fun i => d (Fin.natAdd j i))) / Y
    else 0
  else 0

/-- Summed off-diagonal correlations at fixed subset dimensions, separating
progression error and the union-scaled analytic error. -/
theorem fixed_dimension_offdiagonal_sum_bound
    (M j k : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) :
    ∃ C : ℝ, ∃ b : ℕ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (Q : Finset (Finset ℤ × Finset ℤ))
      (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y B : ℝ) (E : ℕ → ℝ),
      Q ⊆ J.powerset.product J.powerset →
      (∀ p ∈ Q, p.1.card = j ∧ p.2.card = k ∧ p.1 ≠ p.2) →
      1 ≤ D → (D : ℝ) ≤ Real.exp L → Real.exp ((ρ+ρ)*L) ≤ N →
      0 < Y → 0 ≤ B → (∀ q, 0 ≤ E q) → (∀ p ∈ P, p.Prime ∧ N < p) →
      (∀ q ∈ squarefreeCorrelationModuli N, ∀ a < q, a.Coprime q →
        |logPrimeResidue P q a - Y / q.totient| ≤ E q) →
      (∀ (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = k), (S,T) ∈ Q →
        (∀ i, (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i ≠ 0) ∧
        (∀ i, |(Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i| ≤ D)) →
      (∀ d ∈ boundedCorrelationTuples (j+k) N,
        |truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd k i)) *
         truncatedCumulativeSimplexTest M w χ L k (fun i => d (Fin.natAdd j i))| ≤ B) →
      |∑ p ∈ Q, fixedDimensionCorrelation M j k w χ L N P Y p| ≤
        ((J.card : ℝ)^(j+k)) * (B * (∑ q ∈ squarefreeCorrelationModuli N,
          ((2 ^ (j+k)) ^ q.primeFactors.card : ℕ) * E q) / Y) +
        (C * (Real.log L)^b / Real.sqrt L) *
          ∑ t ∈ Finset.range (j+k+1), ((4 * J.card : ℝ) / L)^t := by
  classical
  obtain ⟨C,b,hC,hcorr⟩ := unequal_subset_correlation_error_union_scale M j k w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  refine ⟨C,b,hC,?_⟩
  filter_upwards [hcorr, eventually_ge_atTop (1:ℝ)] with L hL hLone
  intro J Q D N P Y B E hQ hdim hD hDexp hN hY hB hE hP hAP hshift hFbound
  have hLpos : 0 < L := by linarith
  have hR : 0 ≤ C * (Real.log L)^b / Real.sqrt L := by
    have hlog : 0 ≤ Real.log L := Real.log_nonneg hLone
    positivity
  have hK : ∀ p ∈ Q, (p.1 ∪ p.2).card ≤ j+k := by
    intro p hp
    obtain ⟨hs,ht,_⟩ := hdim p hp
    have hh := Finset.card_union_le p.1 p.2
    simpa [hs,ht] using hh
  let A : ℝ := B * (∑ q ∈ squarefreeCorrelationModuli N,
    ((2 ^ (j+k)) ^ q.primeFactors.card : ℕ) * E q) / Y
  let R : ℝ := C * (Real.log L)^b / Real.sqrt L
  have hpoint : ∀ p ∈ Q, |fixedDimensionCorrelation M j k w χ L N P Y p| ≤
      A + R * L^(-((p.1 ∪ p.2).card : ℤ)) := by
    intro p hp
    obtain ⟨hs,ht,hne⟩ := hdim p hp
    obtain ⟨hnz,hbound⟩ := hshift p.1 p.2 hs ht hp
    have hb := hL p.1 p.2 hs ht hne D N P Y B E
    dsimp only at hb
    have hb := hb hD hDexp hnz hbound hN hY hB hFbound hE hP hAP
    simp only [fixedDimensionCorrelation, dif_pos hs, dif_pos ht]
    dsimp [A,R]
    convert hb using 1 <;> ring
  have hsum := subsetPairs_total_error_bound_bounded J Q (j+k) hQ hK L A R hLpos hR
    (fixedDimensionCorrelation M j k w χ L N P Y) hpoint
  have hA : 0 ≤ A := by
    dsimp [A]
    have hsum0 : 0 ≤ ∑ q ∈ squarefreeCorrelationModuli N,
        (((2 ^ (j+k)) ^ q.primeFactors.card : ℕ) : ℝ) * E q := by
      apply Finset.sum_nonneg
      intro q hq
      exact mul_nonneg (by positivity) (hE q)
    exact div_nonneg (mul_nonneg hB hsum0) hY.le
  have hcard : (Q.card : ℝ) ≤ (J.card : ℝ)^(j+k) := by
    have hh := subsetPairs_fixed_dimensions_card_le J Q j k hQ (fun p hp => ⟨(hdim p hp).1, (hdim p hp).2.1⟩)
    exact_mod_cast hh
  calc
    _ ≤ (Q.card : ℝ) * A + R * ∑ t ∈ Finset.range (j+k+1), ((4 * J.card : ℝ) / L)^t := hsum
    _ ≤ (J.card : ℝ)^(j+k) * A + R * ∑ t ∈ Finset.range (j+k+1), ((4 * J.card : ℝ) / L)^t := by gcongr

#print axioms fixed_dimension_offdiagonal_sum_bound
end PrimeShifts
