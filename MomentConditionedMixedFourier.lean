module
public import MomentMixedOffDiagonal
public import PrimorialGivenWeight
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- One shared mixed-test Fourier weight provides both singleton-face
cancellation and the actual primorial-conditioned correlation estimate. -/
theorem mixed_conditioned_correlation_with_offdiagonal_zero
    (M j k : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0) :
    ∃ Z : 𝓢((Fin ((1+1)+(j+k)) → ℝ), ℂ),
      (∀ (a : ℤ) (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = k),
        a ∉ S → a ∉ T → S ≠ T →
        (∫ y, Z y * repeatedCoordinateKernel
          (Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht))) y) = 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (h : Fin ((1+1)+(j+k)) → ℤ) (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y B : ℝ) (b : ℕ),
      1 ≤ D → (D:ℝ) ≤ L^2 → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ N → 0 < Y → 0 ≤ B →
      (∀ d ∈ boundedCorrelationTuples ((1+1)+(j+k)) N, |markedPairTest M j k w χ G L d| ≤ B) →
      (∀ p ∈ P, p.Prime ∧ N < p) →
      let W := primorial (smallRadiusCutoff L)
      b < W → b.Coprime W →
      let T := (boundedCorrelationTuples ((1+1)+(j+k)) N).filter (fun d => ∀ i, (d i).Coprime W)
      let Q := (squarefreeCorrelationModuli N).filter (fun q => q.Coprime W)
      let F : ℂ := ((W : ℂ) / (Nat.totient W : ℂ)) ^ (shiftValues h).card
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      let main : ℂ := (scale*F) * ∫ y, Z y * repeatedCoordinateKernel h y
      |divisorCorrelation (P.filter (fun p => p % W = b)) T h (markedPairTest M j k w χ G L) /
        (Y / (Nat.totient W : ℝ)) - main.re| ≤
        B * (∑ q ∈ Q, ((2 ^ ((1+1)+(j+k))) ^ q.primeFactors.card : ℕ) *
          maxReducedProgressionError P Y (q*W)) / (Y / (Nat.totient W : ℝ)) +
          ‖scale*F‖ * ε := by
  obtain ⟨F,Z,hF,hFc,hrep,hFs,hFm,hleft,hright⟩ :=
    exists_mixed_common_weight_faces M j k w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs
  have hcorr := simplex_conditioned_small_radius_correlation_given F Z hrep ((ρ+ρ)+(ρ+ρ)) hFs
  refine ⟨Z,?_,?_⟩
  · intro a S T hs ht haS haT hne
    exact marked_unequal_subsets_kernel_zero Z a S T hs ht haS haT hne hleft hright
  · intro ε hε
    filter_upwards [hcorr ε hε, eventually_gt_atTop (0:ℝ)] with L hL hLpos
    intro h D N P Y B b hD hDle hnz hbound hN hY hB hFbound hp
    apply hL h D N P _ Y B b hD hDle hnz hbound hN hY hB
    · intro d
      simpa only [markedPairTest] using (hFm L hLpos d).symm
    · exact hFbound
    · exact hp

#print axioms mixed_conditioned_correlation_with_offdiagonal_zero
end PrimeShifts
