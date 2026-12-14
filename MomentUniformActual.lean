module
public import MomentActualErrorSum
public import MomentTruncatedAssembly
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped SchwartzMap ContDiff Topology

/-- A single coefficient bound works for all positive scales and divisor
coordinates in the actual paired test. -/
theorem canonical_paired_test_uniform_bound (M j k : ℕ) (w χ : ℝ → ℝ)
    (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (L : ℝ), 0 < L → ∀ d : Fin (j+k) → ℕ,
      |truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd k i)) *
       truncatedCumulativeSimplexTest M w χ L k (fun i => d (Fin.natAdd j i))| ≤ B := by
  obtain ⟨F,W,hF,hFc,hmatch,_,_,_,_⟩ :=
    canonicalTruncated_paired_correlation_faces M j k w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  obtain ⟨B,hB⟩ := hF.continuous.bounded_above_of_compact_support hFc
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro L hL d
  have hh := hB (WithLp.toLp 2 (fun i => Real.log (d i) / L))
  rw [hmatch L hL d] at hh
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← abs_mul] at hh
  exact hh.trans (le_max_left _ _)


theorem fixed_dimension_offdiagonal_uniform_sum_bound
    (M j k : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) :
    ∃ C B : ℝ, ∃ b : ℕ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (Q : Finset (Finset ℤ × Finset ℤ))
      (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y : ℝ) (E : ℕ → ℝ),
      Q ⊆ J.powerset.product J.powerset →
      (∀ p ∈ Q, p.1.card = j ∧ p.2.card = k ∧ p.1 ≠ p.2) →
      1 ≤ D → (D : ℝ) ≤ Real.exp L → Real.exp ((ρ+ρ)*L) ≤ N →
      0 < Y → (∀ q, 0 ≤ E q) → (∀ p ∈ P, p.Prime ∧ N < p) →
      (∀ q ∈ squarefreeCorrelationModuli N, ∀ a < q, a.Coprime q →
        |logPrimeResidue P q a - Y / q.totient| ≤ E q) →
      (∀ (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = k), (S,T) ∈ Q →
        (∀ i, (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i ≠ 0) ∧
        (∀ i, |(Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i| ≤ D)) →
      |∑ p ∈ Q, fixedDimensionCorrelation M j k w χ L N P Y p| ≤
        ((J.card : ℝ)^(j+k)) * (B * (∑ q ∈ squarefreeCorrelationModuli N,
          ((2 ^ (j+k)) ^ q.primeFactors.card : ℕ) * E q) / Y) +
        (C * (Real.log L)^b / Real.sqrt L) *
          ∑ t ∈ Finset.range (j+k+1), ((4 * J.card : ℝ) / L)^t := by
  obtain ⟨C,b,hC,hcorr⟩ := fixed_dimension_offdiagonal_sum_bound M j k w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  obtain ⟨B,hB,hbound⟩ := canonical_paired_test_uniform_bound M j k w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  refine ⟨C,B,b,hC,hB,?_⟩
  filter_upwards [hcorr, eventually_gt_atTop (0:ℝ)] with L hL hLpos
  intro J Q D N P Y E hQ hdim hD hDexp hN hY hE hP hAP hshift
  exact hL J Q D N P Y B E hQ hdim hD hDexp hN hY hB hE hP hAP hshift
    (fun d _ => hbound L hLpos d)

#print axioms fixed_dimension_offdiagonal_uniform_sum_bound

#print axioms canonical_paired_test_uniform_bound
end PrimeShifts
