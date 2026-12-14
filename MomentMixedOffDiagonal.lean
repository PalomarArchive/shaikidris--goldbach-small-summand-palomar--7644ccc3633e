module
public import MomentMixedFaceTest
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped SchwartzMap ContDiff Topology

/-- Unequal marked subsets contribute no Fourier main term; only the
explicit progression and Fourier errors remain. -/
theorem marked_unequal_subset_correlation_error
    (M j k : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0) :
    ∃ C : ℝ, ∃ b : ℕ, 0 ≤ C ∧
      ∀ᶠ L : ℝ in atTop, ∀ (a : ℤ) (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = k),
      a ∉ S → a ∉ T → S ≠ T →
      ∀ (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y B : ℝ) (E : ℕ → ℝ),
      let h := Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht))
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ N → 0 < Y → 0 ≤ B →
      (∀ d ∈ boundedCorrelationTuples ((1+1)+(j+k)) N,
        |correlationPairTest
            (correlationPairTest (fun d => G (Real.log (d 0) / L)) (fun d => G (Real.log (d 0) / L)))
            (correlationPairTest
              (fun d => truncatedCumulativeSimplexTest M w χ L j d + truncatedCumulativeSimplexTest M w χ L (j+1) (Fin.snoc d 1))
              (fun d => truncatedCumulativeSimplexTest M w χ L k d + truncatedCumulativeSimplexTest M w χ L (k+1) (Fin.snoc d 1))) d| ≤ B) →
      (∀ q, 0 ≤ E q) → (∀ p ∈ P, p.Prime ∧ N < p) →
      (∀ q ∈ squarefreeCorrelationModuli N, ∀ c < q, c.Coprime q →
        |logPrimeResidue P q c - Y / q.totient| ≤ E q) →
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      |divisorCorrelation P (boundedCorrelationTuples ((1+1)+(j+k)) N) h
        (correlationPairTest
          (correlationPairTest (fun d => G (Real.log (d 0) / L)) (fun d => G (Real.log (d 0) / L)))
          (correlationPairTest
            (fun d => truncatedCumulativeSimplexTest M w χ L j d + truncatedCumulativeSimplexTest M w χ L (j+1) (Fin.snoc d 1))
            (fun d => truncatedCumulativeSimplexTest M w χ L k d + truncatedCumulativeSimplexTest M w χ L (k+1) (Fin.snoc d 1)))) / Y| ≤
        B * (∑ q ∈ squarefreeCorrelationModuli N,
          ((2 ^ ((1+1)+(j+k))) ^ q.primeFactors.card : ℕ) * E q) / Y +
          C * (Real.log L)^b * (‖scale‖ / Real.sqrt L) := by
  obtain ⟨W,hzero,C,b,hC,hcorr⟩ := mixed_prime_correlation_with_offdiagonal_zero
    M j k w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs
  refine ⟨C,b,hC,?_⟩
  filter_upwards [hcorr] with L hL
  intro a S T hs ht haS haT hne D N P Y B E
  dsimp only
  intro hD hDexp hnz hbound hN hY hB hFbound hE hP hAP
  have hz := hzero a S T hs ht haS haT hne
  have hb := hL (Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht))) D N P Y B E
    hD hDexp hnz hbound hN hY hB hFbound hE hP hAP
  simp only [hz, mul_zero, Complex.zero_re, sub_zero] at hb
  exact hb

/-- The four-block marked test used by an ordered pair of subset dimensions. -/
noncomputable def markedPairTest (M j k : ℕ) (w χ G : ℝ → ℝ) (L : ℝ) :
    (Fin ((1+1)+(j+k)) → ℕ) → ℝ :=
  correlationPairTest
    (correlationPairTest (fun d => G (Real.log (d 0) / L)) (fun d => G (Real.log (d 0) / L)))
    (correlationPairTest
      (fun d => truncatedCumulativeSimplexTest M w χ L j d + truncatedCumulativeSimplexTest M w χ L (j+1) (Fin.snoc d 1))
      (fun d => truncatedCumulativeSimplexTest M w χ L k d + truncatedCumulativeSimplexTest M w χ L (k+1) (Fin.snoc d 1)))

noncomputable def markedPairShift (j k : ℕ) (a : ℤ) (p : Finset ℤ × Finset ℤ) :
    Fin ((1+1)+(j+k)) → ℤ := by
  classical
  exact if hs : p.1.card = j then if ht : p.2.card = k then
    Fin.append (fun _ : Fin (1+1) => a) (Fin.append (p.1.orderEmbOfFin hs) (p.2.orderEmbOfFin ht))
    else fun _ => 0 else fun _ => 0

/-- Sum the actual unequal-subset marked correlations at fixed dimensions,
retaining the individual shift-dependent Fourier errors. -/
theorem marked_offdiagonal_correlation_sum
    (M j k : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0) :
    ∃ C : ℝ, ∃ b : ℕ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (Q : Finset (Finset ℤ × Finset ℤ)) (a : ℤ)
      (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y B : ℝ) (E : ℕ → ℝ),
      (∀ p ∈ Q, p.1.card = j ∧ p.2.card = k ∧ a ∉ p.1 ∧ a ∉ p.2 ∧ p.1 ≠ p.2) →
      1 ≤ D → (D : ℝ) ≤ Real.exp L →
      (∀ p ∈ Q, (∀ t, markedPairShift j k a p t ≠ 0) ∧ (∀ t, |markedPairShift j k a p t| ≤ D)) →
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ N → 0 < Y → 0 ≤ B →
      (∀ d ∈ boundedCorrelationTuples ((1+1)+(j+k)) N, |markedPairTest M j k w χ G L d| ≤ B) →
      (∀ q, 0 ≤ E q) → (∀ p ∈ P, p.Prime ∧ N < p) →
      (∀ q ∈ squarefreeCorrelationModuli N, ∀ c < q, c.Coprime q →
        |logPrimeResidue P q c - Y / q.totient| ≤ E q) →
      |∑ p ∈ Q, divisorCorrelation P (boundedCorrelationTuples ((1+1)+(j+k)) N)
          (markedPairShift j k a p) (markedPairTest M j k w χ G L) / Y| ≤
      ∑ p ∈ Q, (B * (∑ q ∈ squarefreeCorrelationModuli N,
          ((2 ^ ((1+1)+(j+k))) ^ q.primeFactors.card : ℕ) * E q) / Y +
          C * (Real.log L)^b * (‖(L:ℂ)^(-((shiftValues (markedPairShift j k a p)).card:ℤ))‖ / Real.sqrt L)) := by
  classical
  obtain ⟨C,b,hC,hpoint⟩ := marked_unequal_subset_correlation_error M j k w χ G ρ r hρ hr
    hw hwcompact hχ hcut hvanish hG hGc hGs
  refine ⟨C,b,hC,?_⟩
  filter_upwards [hpoint] with L hL
  intro Q a D N P Y B E hdim hD hDexp hshift hN hY hB hbound hE hP hAP
  calc
    _ ≤ ∑ p ∈ Q, |divisorCorrelation P (boundedCorrelationTuples ((1+1)+(j+k)) N)
          (markedPairShift j k a p) (markedPairTest M j k w χ G L) / Y| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hs,ht,haS,haT,hne⟩ := hdim p hp
      obtain ⟨hnz,hsize⟩ := hshift p hp
      have hh := hL a p.1 p.2 hs ht haS haT hne D N P Y B E
      dsimp only at hh
      have hnz' : ∀ t, (Fin.append (fun _ : Fin (1+1) => a) (Fin.append (p.1.orderEmbOfFin hs) (p.2.orderEmbOfFin ht))) t ≠ 0 := by
        simpa only [markedPairShift,dite_eq_left hs,dite_eq_left ht] using hnz
      have hsize' : ∀ t, |(Fin.append (fun _ : Fin (1+1) => a) (Fin.append (p.1.orderEmbOfFin hs) (p.2.orderEmbOfFin ht))) t| ≤ D := by
        simpa only [markedPairShift,dite_eq_left hs,dite_eq_left ht] using hsize
      have hh := hh hD hDexp hnz' hsize' hN hY hB hbound hE hP hAP
      simpa only [markedPairShift,markedPairTest,dite_eq_left hs,dite_eq_left ht] using hh

#print axioms marked_offdiagonal_correlation_sum
#print axioms marked_unequal_subset_correlation_error
end PrimeShifts
