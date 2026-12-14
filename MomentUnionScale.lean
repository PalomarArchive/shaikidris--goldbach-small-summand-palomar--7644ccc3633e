module
public import MomentSubsetError
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped SchwartzMap ContDiff Topology

/-- The distinct coordinates of the paired tuple are exactly the union of the
original subsets, including overlaps and empty subsets. -/
theorem paired_shiftValues_eq_union (S T : Finset ℤ) {j k : ℕ}
    (hs : S.card = j) (ht : T.card = k) :
    shiftValues (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) = S ∪ T := by
  classical
  ext a
  simp only [shiftValues, mem_image, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨i,hi⟩
    induction i using Fin.addCases with
    | left q =>
      left
      simp only [Fin.append_left] at hi
      rw [← hi]
      exact S.orderEmbOfFin_mem hs q
    | right q =>
      right
      simp only [Fin.append_right] at hi
      rw [← hi]
      exact T.orderEmbOfFin_mem ht q
  · rintro (ha | ha)
    · have hr : a ∈ Set.range (S.orderEmbOfFin hs) := by
        rw [Finset.range_orderEmbOfFin]
        exact ha
      obtain ⟨q,hq⟩ := hr
      refine ⟨Fin.castAdd k q, ?_⟩
      simpa only [Fin.append_left] using hq
    · have hr : a ∈ Set.range (T.orderEmbOfFin ht) := by
        rw [Finset.range_orderEmbOfFin]
        exact ha
      obtain ⟨q,hq⟩ := hr
      refine ⟨Fin.natAdd j q, ?_⟩
      simpa only [Fin.append_right] using hq

/-- The Fourier scale in the paired correlation is the reciprocal power of
the number of distinct shifts, not the sum of the two subset sizes. -/
theorem paired_shift_scale_norm (S T : Finset ℤ) {j k : ℕ}
    (hs : S.card = j) (ht : T.card = k) (L : ℝ) (hL : 0 ≤ L) :
    ‖(L:ℂ)^(-((shiftValues (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht))).card:ℤ))‖ =
      L ^ (-((S ∪ T).card : ℤ)) := by
  rw [paired_shiftValues_eq_union S T hs ht, norm_zpow]
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL]


theorem unequal_subset_correlation_error_union_scale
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
      |divisorCorrelation P (boundedCorrelationTuples (j+k) N) h
        (fun d => truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd k i)) *
          truncatedCumulativeSimplexTest M w χ L k (fun i => d (Fin.natAdd j i))) / Y| ≤
        B * (∑ q ∈ squarefreeCorrelationModuli N,
          ((2 ^ (j+k)) ^ q.primeFactors.card : ℕ) * E q) / Y +
          C * (Real.log L)^b * (L^(-((S ∪ T).card : ℤ)) / Real.sqrt L) := by
  obtain ⟨C,b,hC,hcorr⟩ := unequal_subset_correlation_error M j k w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  refine ⟨C,b,hC,?_⟩
  filter_upwards [hcorr, eventually_gt_atTop (0:ℝ)] with L hL hLpos
  intro S T hs ht hne D N P Y B E
  dsimp only
  intro hD hDexp hnz hbound hN hY hB hFbound hE hP hAP
  have hb := hL S T hs ht hne D N P Y B E
  dsimp only at hb
  have hb := hb hD hDexp hnz hbound hN hY hB hFbound hE hP hAP
  simpa only [paired_shift_scale_norm S T hs ht L hLpos.le] using hb

#print axioms unequal_subset_correlation_error_union_scale

#print axioms paired_shiftValues_eq_union
#print axioms paired_shift_scale_norm
end PrimeShifts
