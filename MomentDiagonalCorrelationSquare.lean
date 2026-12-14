module
public import MomentBochnerTonelli
public import MomentDiagonalCorrelationTranslations
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The canonical diagonal square integral uses the same weight as the
prime-correlation estimate and face cancellations. -/
theorem diagonal_simplex_prime_correlation_with_square
    (M j : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) :
    ∃ W : 𝓢((Fin (j+j) → ℝ), ℂ),
      (∀ h : Fin j → ℤ, Function.Injective h →
        (∫ y, W y * repeatedCoordinateKernel (Fin.append h h) y) =
          ((∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
            (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ) : ℂ)) ∧
      (∀ h : Fin j → ℤ, Function.Injective h →
        (∫ y, W y * repeatedCoordinateKernel (Fin.append h h) y) =
          physicalPairOperators (fun v : Fin (j+j) → ℝ =>
            ((orthantCumulative (lightTruncatedSimplexIntegrand M j w χ)
              (fun q => v (Fin.castAdd j q)) : ℝ) : ℂ) *
            ((orthantCumulative (lightTruncatedSimplexIntegrand M j w χ)
              (fun q => v (Fin.natAdd j q)) : ℝ) : ℂ)) (diagonalPairList j) (fun _ => 0)) ∧
      (∀ (v : Fin (j+j) → ℝ) (i : Fin j), (∀ q, 0 ≤ v q) → v (Fin.castAdd j i) = 0 →
        (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y (Fin.castAdd j i) : ℂ))) = 0) ∧
      (∀ (v : Fin (j+j) → ℝ) (i : Fin j), (∀ q, 0 ≤ v q) → v (Fin.natAdd j i) = 0 →
        (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y (Fin.natAdd j i) : ℂ))) = 0) ∧
      ∃ C : ℝ, ∃ b : ℕ, 0 ≤ C ∧
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin (j+j) → ℤ) (D : ℤ) (N : ℕ)
      (P : Finset ℕ) (Y B : ℝ) (E : ℕ → ℝ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      Real.exp ((ρ+ρ)*L) ≤ N → 0 < Y → 0 ≤ B →
      (∀ d ∈ boundedCorrelationTuples (j+j) N,
        |truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd j i)) *
         truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.natAdd j i))| ≤ B) →
      (∀ q, 0 ≤ E q) → (∀ p ∈ P, p.Prime ∧ N < p) →
      (∀ q ∈ squarefreeCorrelationModuli N, ∀ a < q, a.Coprime q →
        |logPrimeResidue P q a - Y / q.totient| ≤ E q) →
      let S : ℂ := ∏' p : ℕ, singularPrimeFactor (j+j) h p
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      let main : ℂ := (scale*S) * ∫ y, W y * repeatedCoordinateKernel h y
      |divisorCorrelation P (boundedCorrelationTuples (j+j) N) h
        (fun d => truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd j i)) *
          truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.natAdd j i))) / Y - main.re| ≤
        B * (∑ q ∈ squarefreeCorrelationModuli N,
          ((2 ^ (j+j)) ^ q.primeFactors.card : ℕ) * E q) / Y +
          C * (Real.log L)^b * (‖scale‖ / Real.sqrt L) := by
  obtain ⟨W,ht,hp,hl,hright,C,b,hC,hcorr⟩ :=
    diagonal_simplex_prime_correlation_with_translations M j w χ ρ r hρ hr
      hw hwcompact hχ hcut hvanish
  refine ⟨W,?_,hp,hl,hright,C,b,hC,hcorr⟩
  intro h hh
  rw [ht h hh, canonical_diagonal_translations_square M j w χ ρ r hw hwcompact hχ hcut hvanish]

#print axioms diagonal_simplex_prime_correlation_with_square
end PrimeShifts
