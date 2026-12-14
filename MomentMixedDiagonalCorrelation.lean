module
public import MomentMarkedIntegrate
public import CorrelationGivenWeight
@[expose] public section
namespace PrimeShifts
open MeasureTheory Set Finset Filter
open scoped Topology ContDiff SchwartzMap

/-- The actual marked diagonal correlation has the evaluated square integral
as its main coefficient, with progression and Fourier errors explicit. -/
theorem mixed_diagonal_correlation_square (M j : ℕ)
    (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0) :
    ∃ C : ℝ, ∃ b : ℕ, 0 ≤ C ∧
      ∀ᶠ L : ℝ in atTop, ∀ (a : ℤ) (f : Fin j → ℤ) (D : ℤ) (N : ℕ)
      (P : Finset ℕ) (Y B : ℝ) (E : ℕ → ℝ),
      Function.Injective f → (∀ i, f i ≠ a) →
      let h : Fin ((1+1)+(j+j)) → ℤ := Fin.append (fun _ : Fin (1+1) => a) (Fin.append f f)
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ N → 0 < Y → 0 ≤ B →
      (∀ d ∈ boundedCorrelationTuples ((1+1)+(j+j)) N,
        |correlationPairTest
            (correlationPairTest (fun d => G (Real.log (d 0) / L)) (fun d => G (Real.log (d 0) / L)))
            (correlationPairTest
              (fun d => truncatedCumulativeSimplexTest M w χ L j d + truncatedCumulativeSimplexTest M w χ L (j+1) (Fin.snoc d 1))
              (fun d => truncatedCumulativeSimplexTest M w χ L j d + truncatedCumulativeSimplexTest M w χ L (j+1) (Fin.snoc d 1))) d| ≤ B) →
      (∀ q, 0 ≤ E q) → (∀ p ∈ P, p.Prime ∧ N < p) →
      (∀ q ∈ squarefreeCorrelationModuli N, ∀ c < q, c.Coprime q →
        |logPrimeResidue P q c - Y / q.totient| ≤ E q) →
      let S : ℂ := ∏' p : ℕ, singularPrimeFactor ((1+1)+(j+j)) h p
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      let main : ℂ := (scale*S) * (((∫ x : ℝ in Set.Ioi (0:ℝ), (deriv G x)^2) *
        (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
          (lightTruncatedSimplexIntegrand M j w χ u +
            ∫ x in Set.Ici (0:ℝ), lightTruncatedSimplexIntegrand M (j+1) w χ (Fin.snoc u x))^2) : ℝ) : ℂ)
      |divisorCorrelation P (boundedCorrelationTuples ((1+1)+(j+j)) N) h
        (correlationPairTest
          (correlationPairTest (fun d => G (Real.log (d 0) / L)) (fun d => G (Real.log (d 0) / L)))
          (correlationPairTest
            (fun d => truncatedCumulativeSimplexTest M w χ L j d + truncatedCumulativeSimplexTest M w χ L (j+1) (Fin.snoc d 1))
            (fun d => truncatedCumulativeSimplexTest M w χ L j d + truncatedCumulativeSimplexTest M w χ L (j+1) (Fin.snoc d 1)))) / Y - main.re| ≤
        B * (∑ q ∈ squarefreeCorrelationModuli N,
          ((2 ^ ((1+1)+(j+j))) ^ q.primeFactors.card : ℕ) * E q) / Y +
          C * (Real.log L)^b * (‖scale‖ / Real.sqrt L) := by
  obtain ⟨F,W,hF,hFc,hrep,hFs,hmatch,hoff,hdiag⟩ :=
    mixed_actual_weight_diagonal_square M j w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs
  obtain ⟨C,b,hC,hcorr⟩ := simplex_prime_correlation_given_weight F W hrep ((ρ+ρ)+(ρ+ρ)) hFs
  refine ⟨C,b,hC,?_⟩
  filter_upwards [hcorr,eventually_gt_atTop (0:ℝ)] with L hcorrL hL
  intro a f D N P Y B E hinj ha
  dsimp only
  intro hD hDexp hnz hbound hN hY hB hFbound hE hP hAP
  have hh := hcorrL (Fin.append (fun _ : Fin (1+1) => a) (Fin.append f f)) D N P _ Y B E
    hD hDexp hnz hbound hN hY hB (fun d => (hmatch L hL d).symm) hFbound hE hP hAP
  dsimp only at hh ⊢
  rw [hdiag a f hinj ha] at hh
  exact hh

#print axioms mixed_diagonal_correlation_square
end PrimeShifts
