module
public import PrimorialGivenWeight
public import MomentTruncatedAssembly
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The same Fourier weight gives both face cancellation and the actual
class-conditioned paired divisor correlation. -/
theorem paired_conditioned_correlation_with_faces
    (M j k : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) :
    ∃ Z : 𝓢((Fin (j+k) → ℝ), ℂ),
      (∀ (v : Fin (j+k) → ℝ) (i : Fin j), (∀ q, 0 ≤ v q) → v (Fin.castAdd k i) = 0 →
        (∫ y, (coordinateModulation v y * Z y) * (1 + Complex.I * (y (Fin.castAdd k i) : ℂ))) = 0) ∧
      (∀ (v : Fin (j+k) → ℝ) (i : Fin k), (∀ q, 0 ≤ v q) → v (Fin.natAdd j i) = 0 →
        (∫ y, (coordinateModulation v y * Z y) * (1 + Complex.I * (y (Fin.natAdd j i) : ℂ))) = 0) ∧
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
  classical
  obtain ⟨F,Z,hF,hFc,hmatch,hsupport,hrep,hl,hright⟩ :=
    canonicalTruncated_paired_correlation_faces M j k w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  have hsimplex : ∀ x : Fin (j+k) → ℝ, (∀ i, 0 ≤ x i) → ρ+ρ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0 := fun x hx hs => hsupport x hx (le_of_lt hs)
  have hcorr := simplex_conditioned_small_radius_correlation_given F Z hrep (ρ+ρ) hsimplex
  refine ⟨Z,hl,hright,?_⟩
  intro ε hε
  filter_upwards [hcorr ε hε, eventually_gt_atTop (0:ℝ)] with L hL hLpos
  intro h D N P Y H b hD hDle hnz hbound hN hY hH hFbound hp
  apply hL h D N P _ Y H b hD hDle hnz hbound hN hY hH
  · intro d
    simpa only [Complex.ofReal_mul] using (hmatch L hLpos d).symm
  · exact hFbound
  · exact hp

#print axioms paired_conditioned_correlation_with_faces
end PrimeShifts
