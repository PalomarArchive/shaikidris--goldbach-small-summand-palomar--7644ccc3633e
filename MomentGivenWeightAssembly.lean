module
public import MomentTruncatedAssembly
public import CorrelationGivenWeight
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped ContDiff SchwartzMap Topology

theorem paired_simplex_prime_correlation_with_faces
    (M j k : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) :
    ∃ W : 𝓢((Fin (j+k) → ℝ), ℂ),
      (∀ (v : Fin (j+k) → ℝ) (i : Fin j), (∀ q, 0 ≤ v q) → v (Fin.castAdd k i) = 0 →
        (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y (Fin.castAdd k i) : ℂ))) = 0) ∧
      (∀ (v : Fin (j+k) → ℝ) (i : Fin k), (∀ q, 0 ≤ v q) → v (Fin.natAdd j i) = 0 →
        (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y (Fin.natAdd j i) : ℂ))) = 0) ∧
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
  obtain ⟨F,W,hF,hFc,hFm,hFs,hrep,hl,hright⟩ :=
    canonicalTruncated_paired_correlation_faces M j k w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  have hsimplex : ∀ x : Fin (j+k) → ℝ, (∀ i, 0 ≤ x i) → ρ+ρ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0 := fun x hx hs => hFs x hx (le_of_lt hs)
  obtain ⟨C,b,hC,hcorr⟩ := simplex_prime_correlation_given_weight F W hrep (ρ+ρ) hsimplex
  refine ⟨W,hl,hright,C,b,hC,?_⟩
  filter_upwards [hcorr, eventually_gt_atTop (0:ℝ)] with L hcorrL hL
  intro h D N P Y B E hD hDexp hnz hbound hN hY hB hFbound hE hP hAP
  apply hcorrL h D N P _ Y B E hD hDexp hnz hbound hN hY hB
  · intro d
    simpa only [Complex.ofReal_mul] using (hFm L hL d).symm
  · exact hFbound
  · exact hE
  · exact hP
  · exact hAP


#print axioms paired_simplex_prime_correlation_with_faces
end PrimeShifts
