module
public import MomentSubsetOffDiagonal
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped SchwartzMap ContDiff Topology

/-- Unequal ordered subsets have only the analytic and progression errors in
the paired correlation estimate. The progression input stays explicit. -/
theorem unequal_subset_correlation_error
    (M j k : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) :
    ∃ C : ℝ, ∃ b : ℕ, 0 ≤ C ∧
      ∀ᶠ L : ℝ in atTop, ∀ (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = k), S ≠ T →
      ∀ (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y B : ℝ) (E : ℕ → ℝ),
      let h := Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      Real.exp ((ρ+ρ)*L) ≤ N → 0 < Y → 0 ≤ B →
      (∀ d ∈ boundedCorrelationTuples (j+k) N,
        |truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd k i)) *
         truncatedCumulativeSimplexTest M w χ L k (fun i => d (Fin.natAdd j i))| ≤ B) →
      (∀ q, 0 ≤ E q) → (∀ p ∈ P, p.Prime ∧ N < p) →
      (∀ q ∈ squarefreeCorrelationModuli N, ∀ a < q, a.Coprime q →
        |logPrimeResidue P q a - Y / q.totient| ≤ E q) →
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      |divisorCorrelation P (boundedCorrelationTuples (j+k) N) h
        (fun d => truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd k i)) *
          truncatedCumulativeSimplexTest M w χ L k (fun i => d (Fin.natAdd j i))) / Y| ≤
        B * (∑ q ∈ squarefreeCorrelationModuli N,
          ((2 ^ (j+k)) ^ q.primeFactors.card : ℕ) * E q) / Y +
          C * (Real.log L)^b * (‖scale‖ / Real.sqrt L) := by
  obtain ⟨W,hzero,C,b,hC,hcorr⟩ :=
    paired_correlation_with_unequal_subset_kernel_zero M j k w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  refine ⟨C,b,hC,?_⟩
  filter_upwards [hcorr] with L hL
  intro S T hs ht hne D N P Y B E
  dsimp only
  intro hD hDexp hnz hbound hN hY hB hFbound hE hP hAP
  have hz := hzero S T hs ht hne
  have hb := hL (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) D N P Y B E
    hD hDexp hnz hbound hN hY hB hFbound hE hP hAP
  simp only [hz, mul_zero, Complex.zero_re, sub_zero] at hb
  exact hb

#print axioms unequal_subset_correlation_error
end PrimeShifts
