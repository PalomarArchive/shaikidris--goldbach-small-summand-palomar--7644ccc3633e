module
public import MomentConditionedFourthAssembly
public import PrimorialGivenWeight
public import MomentFourthExtension
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- A single Fourier weight controls every conditioned four-block
correlation at the fixed dimensions, with qW progression error explicit. -/
theorem four_conditioned_correlation_with_uniform_coefficient
    (M j k l m : ℕ) (w χ : ℝ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0) :
    ∃ (Z : 𝓢((Fin ((j+k)+(l+m)) → ℝ), ℂ)) (B : ℝ), 0 ≤ B ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (h : Fin ((j+k)+(l+m)) → ℤ) (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y : ℝ) (b : ℕ),
      1 ≤ D → (D:ℝ) ≤ L^2 → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ N → 0 < Y →
      (∀ p ∈ P, p.Prime ∧ N < p) →
      let W := primorial (smallRadiusCutoff L)
      b < W → b.Coprime W →
      let T := (boundedCorrelationTuples ((j+k)+(l+m)) N).filter (fun d => ∀ i, (d i).Coprime W)
      let Q := (squarefreeCorrelationModuli N).filter (fun q => q.Coprime W)
      let F : ℂ := ((W : ℂ) / (Nat.totient W : ℂ)) ^ (shiftValues h).card
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      let main : ℂ := (scale*F) * ∫ y, Z y * repeatedCoordinateKernel h y
      |divisorCorrelation (P.filter (fun p => p % W = b)) T h
        (correlationPairTest
          (correlationPairTest (truncatedCumulativeSimplexTest M w χ L j) (truncatedCumulativeSimplexTest M w χ L k))
          (correlationPairTest (truncatedCumulativeSimplexTest M w χ L l) (truncatedCumulativeSimplexTest M w χ L m))) /
        (Y / (Nat.totient W : ℝ)) - main.re| ≤
        B * (∑ q ∈ Q, ((2 ^ ((j+k)+(l+m))) ^ q.primeFactors.card : ℕ) *
          maxReducedProgressionError P Y (q*W)) / (Y / (Nat.totient W : ℝ)) +
          ‖scale*F‖ * ε := by
  obtain ⟨F,hF,hFc,hFs,hFm⟩ := exists_four_complex_test_extension M j k l m w χ ρ hρ hw hwcompact hχ hcut
  obtain ⟨Z,hrep⟩ := compact_test_damped_fourier F hFc hF
  obtain ⟨B,hB,hbound⟩ := four_simplex_test_uniform_bound M j k l m w χ ρ hρ hw hwcompact hχ hcut
  have hcorr := simplex_conditioned_small_radius_correlation_given F Z hrep ((ρ+ρ)+(ρ+ρ)) hFs
  refine ⟨Z,B,hB,?_⟩
  intro ε hε
  filter_upwards [hcorr ε hε, eventually_gt_atTop (0:ℝ)] with L hL hLpos
  intro h D N P Y b hD hDle hnz hshift hN hY hp
  apply hL h D N P _ Y B b hD hDle hnz hshift hN hY hB
  · intro d
    exact (hFm L hLpos d).symm
  · intro d hd
    exact hbound L hLpos d
  · exact hp

#print axioms four_conditioned_correlation_with_uniform_coefficient
end PrimeShifts
