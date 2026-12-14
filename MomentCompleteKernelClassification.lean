module
public import MomentDiagonalKernelClassification
public import MomentSubsetOffDiagonal
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- For every pair of fixed dimensions, one Fourier weight gives the full
ordered-subset kernel classification and the matching correlation estimate. -/
theorem paired_correlation_with_complete_kernel_classification
    (M j k : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) :
    ∃ W : 𝓢((Fin (j+k) → ℝ), ℂ),
      (∀ (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = k),
        (∫ y, W y * repeatedCoordinateKernel
          (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) y) =
        if S = T then
          ((∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
            (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ) : ℂ)
        else 0) ∧
      ∃ C : ℝ, ∃ b : ℕ, 0 ≤ C ∧
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin (j+k) → ℤ) (D : ℤ) (N : ℕ)
      (P : Finset ℕ) (Y B : ℝ) (E : ℕ → ℝ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      Real.exp ((ρ+ρ)*L) ≤ N → 0 < Y → 0 ≤ B →
      (∀ d ∈ boundedCorrelationTuples (j+k) N,
        |truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd k i)) *
         truncatedCumulativeSimplexTest M w χ L k (fun i => d (Fin.natAdd j i))| ≤ B) →
      (∀ q, 0 ≤ E q) → (∀ p ∈ P, p.Prime ∧ N < p) →
      (∀ q ∈ squarefreeCorrelationModuli N, ∀ a < q, a.Coprime q →
        |logPrimeResidue P q a - Y / q.totient| ≤ E q) →
      let S : ℂ := ∏' p : ℕ, singularPrimeFactor (j+k) h p
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      let main : ℂ := (scale*S) * ∫ y, W y * repeatedCoordinateKernel h y
      |divisorCorrelation P (boundedCorrelationTuples (j+k) N) h
        (fun d => truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd k i)) *
          truncatedCumulativeSimplexTest M w χ L k (fun i => d (Fin.natAdd j i))) / Y - main.re| ≤
        B * (∑ q ∈ squarefreeCorrelationModuli N,
          ((2 ^ (j+k)) ^ q.primeFactors.card : ℕ) * E q) / Y +
          C * (Real.log L)^b * (‖scale‖ / Real.sqrt L) := by
  classical
  by_cases hdim : j = k
  · subst k
    obtain ⟨W,hclass,hsquare,hphysical,hl,hright,C,b,hC,hcorr⟩ :=
      diagonal_simplex_prime_correlation_with_kernel_classification M j w χ ρ r hρ hr
        hw hwcompact hχ hcut hvanish
    exact ⟨W,hclass,C,b,hC,hcorr⟩
  · obtain ⟨W,hzero,C,b,hC,hcorr⟩ :=
      paired_correlation_with_unequal_subset_kernel_zero M j k w χ ρ r hρ hr
        hw hwcompact hχ hcut hvanish
    refine ⟨W,?_,C,b,hC,hcorr⟩
    intro S T hs ht
    have hne : S ≠ T := by
      intro he
      subst T
      exact hdim (hs.symm.trans ht)
    simp only [hne, ite_false]
    exact hzero S T hs ht hne

#print axioms paired_correlation_with_complete_kernel_classification
end PrimeShifts
