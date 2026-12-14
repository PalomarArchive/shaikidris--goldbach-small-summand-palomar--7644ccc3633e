module
public import CorrelationSimplexSupport
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- Prime-source correlation with the concrete simplex Fourier main term.
The short-interval progression errors remain explicit inputs. -/
theorem simplex_prime_correlation_of_progression_errors {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F)
    (σ : ℝ)
    (hSimplex : ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) → σ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0) :
    ∃ W : 𝓢((Fin m → ℝ), ℂ), ∃ C : ℝ, ∃ n : ℕ, 0 ≤ C ∧
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin m → ℤ) (D : ℤ) (N : ℕ)
      (P : Finset ℕ) (f : (Fin m → ℕ) → ℝ) (Y M : ℝ) (E : ℕ → ℝ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      Real.exp (σ*L) ≤ N → 0 < Y → 0 ≤ M →
      (∀ d, (f d : ℂ) = F (WithLp.toLp 2 (fun i => Real.log (d i)/L))) →
      (∀ d ∈ boundedCorrelationTuples m N, |f d| ≤ M) → (∀ q, 0 ≤ E q) →
      (∀ p ∈ P, p.Prime ∧ N < p) →
      (∀ q ∈ squarefreeCorrelationModuli N, ∀ a < q, a.Coprime q →
        |logPrimeResidue P q a - Y / q.totient| ≤ E q) →
      let S : ℂ := ∏' p : ℕ, singularPrimeFactor m h p
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      let main : ℂ := (scale*S) * ∫ y, W y * repeatedCoordinateKernel h y
      |divisorCorrelation P (boundedCorrelationTuples m N) h f / Y - main.re| ≤
        M * (∑ q ∈ squarefreeCorrelationModuli N,
          ((2 ^ m) ^ q.primeFactors.card : ℕ) * E q) / Y +
          C * (Real.log L)^n * (‖scale‖ / Real.sqrt L) := by
  classical
  obtain ⟨W,C,n,hC,hfourier⟩ := compact_test_density_asymptotic F hcompact hsmooth
  refine ⟨W,C,n,hC,?_⟩
  filter_upwards [hfourier, eventually_gt_atTop (0:ℝ)] with L hfourierL hL
  intro h D N P f Y M E hD hDexp hshift hDbound hN hY hM hF hFbound hE hP hAP
  let S : ℂ := ∏' p : ℕ, singularPrimeFactor m h p
  let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
  let main : ℂ := (scale*S) * ∫ y, W y * repeatedCoordinateKernel h y
  let η : ℝ := C * (Real.log L)^n * (‖scale‖ / Real.sqrt L)
  have hEval : |divisorDensity (boundedCorrelationTuples m N) h f - main.re| ≤ η := by
    have hb := hfourierL h D hD hDexp hshift hDbound
    have heq := simplex_divisorDensity_eq_full_tsum h L σ N F f hL hN hF hSimplex
    rw [← heq] at hb
    have hre := Complex.abs_re_le_norm ((divisorDensity (boundedCorrelationTuples m N) h f : ℂ) - main)
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    exact hre.trans hb
  apply divisorCorrelation_transfer P (squarefreeCorrelationModuli N)
    (boundedCorrelationTuples m N) h f Y M main.re η E hY hM hFbound hE
  · exact fun q hq => (mem_Icc.mp (mem_filter.mp hq).1).1
  · intro d hd
    obtain ⟨_,hsf,hprod⟩ := mem_filter.mp (show d ∈ supportedDivisorTuples _ N from hd)
    exact ⟨correlationModulus_mem_cutoff d hsf hprod,hsf⟩
  · exact fun p hp => ⟨(hP p hp).1, fun q hq =>
      (mem_Icc.mp (mem_filter.mp hq).1).2.trans_lt (hP p hp).2⟩
  · exact hAP
  · exact hEval

#print axioms simplex_prime_correlation_of_progression_errors
end PrimeShifts
