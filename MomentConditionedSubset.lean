module
public import MomentConditionedFaces
public import MomentSubsetOffDiagonal
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The same weight supplies class-conditioned correlations and cancellation
for every unequal pair of actual subsets. -/
theorem paired_conditioned_correlation_with_subset_cancellation
    (M j k : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) :
    ∃ Z : 𝓢((Fin (j+k) → ℝ), ℂ),
      (∀ (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = k), S ≠ T →
        (∫ y, Z y * repeatedCoordinateKernel
          (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) y) = 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (h : Fin (j+k) → ℤ) (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y H : ℝ) (b : ℕ),
      1 ≤ D → (D:ℝ) ≤ L^2 → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      Real.exp ((ρ+ρ)*L) ≤ N → 0 < Y → 0 ≤ H →
      (∀ d ∈ boundedCorrelationTuples (j+k) N,
        |truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd k i)) *
         truncatedCumulativeSimplexTest M w χ L k (fun i => d (Fin.natAdd j i))| ≤ H) →
      (∀ p ∈ P, p.Prime ∧ N < p) →
      let W := primorial (smallRadiusCutoff L)
      b < W → b.Coprime W →
      let T := (boundedCorrelationTuples (j+k) N).filter (fun d => ∀ i, (d i).Coprime W)
      let Q := (squarefreeCorrelationModuli N).filter (fun q => q.Coprime W)
      let B : ℂ := ((W : ℂ) / (Nat.totient W : ℂ)) ^ (shiftValues h).card
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      let main : ℂ := (scale*B) * ∫ y, Z y * repeatedCoordinateKernel h y
      |divisorCorrelation (P.filter (fun p => p % W = b)) T h
        (fun d => truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd k i)) *
          truncatedCumulativeSimplexTest M w χ L k (fun i => d (Fin.natAdd j i))) /
        (Y / (Nat.totient W : ℝ)) - main.re| ≤
        H * (∑ q ∈ Q, ((2 ^ (j+k)) ^ q.primeFactors.card : ℕ) *
          maxReducedProgressionError P Y (q*W)) / (Y / (Nat.totient W : ℝ)) +
          ‖scale*B‖ * ε := by
  obtain ⟨Z,hl,hright,hcorr⟩ :=
    paired_conditioned_correlation_with_faces M j k w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  refine ⟨Z,?_,hcorr⟩
  intro S T hs ht hne
  exact ordered_subsets_kernel_zero Z S T hs ht hne hl hright

#print axioms paired_conditioned_correlation_with_subset_cancellation
end PrimeShifts
