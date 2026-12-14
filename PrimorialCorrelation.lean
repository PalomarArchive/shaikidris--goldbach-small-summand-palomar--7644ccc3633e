module
public import PrimorialFiniteBridge
public import ConditionedCorrelation
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- The small-radius primorial Fourier main term connected to actual
conditioned prime-source correlations, with qW progression errors explicit. -/
theorem simplex_conditioned_small_radius_correlation {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F)
    (σ : ℝ)
    (hSimplex : ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) → σ < ∑ i, x i →
      F (WithLp.toLp 2 x) = 0) :
    ∃ A : 𝓢((Fin m → ℝ), ℂ), ∀ ε : ℝ, 0 < ε →
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin m → ℤ) (D : ℤ) (N : ℕ)
      (P : Finset ℕ) (f : (Fin m → ℕ) → ℝ) (Y M : ℝ) (b : ℕ),
      1 ≤ D → (D : ℝ) ≤ L^2 → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      Real.exp (σ*L) ≤ N → 0 < Y → 0 ≤ M →
      (∀ d, (f d : ℂ) = F (WithLp.toLp 2 (fun i => Real.log (d i)/L))) →
      (∀ d ∈ boundedCorrelationTuples m N, |f d| ≤ M) →
      (∀ p ∈ P, p.Prime ∧ N < p) →
      let W := primorial (smallRadiusCutoff L)
      b < W → b.Coprime W →
      let T := (boundedCorrelationTuples m N).filter (fun d => ∀ i, (d i).Coprime W)
      let Q := (squarefreeCorrelationModuli N).filter (fun q => q.Coprime W)
      let B : ℂ := ((W : ℂ) / (Nat.totient W : ℂ)) ^ (shiftValues h).card
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      let main : ℂ := (scale*B) * ∫ y, A y * repeatedCoordinateKernel h y
      |divisorCorrelation (P.filter (fun p => p % W = b)) T h f /
        (Y / (Nat.totient W : ℝ)) - main.re| ≤
        M * (∑ q ∈ Q, ((2 ^ m) ^ q.primeFactors.card : ℕ) *
          maxReducedProgressionError P Y (q*W)) / (Y / (Nat.totient W : ℝ)) +
          ‖scale*B‖ * ε := by
  classical
  obtain ⟨A,hA⟩ := compact_test_small_radius_density_little_o_no_exp F hcompact hsmooth
  refine ⟨A, ?_⟩
  intro ε hε
  filter_upwards [hA ε hε, eventually_gt_atTop (0:ℝ)] with L hAL hL
  intro h D N P f Y M b hD hDle hshift hbound hN hY hM hmatch hf hp
  intro W hb hbc
  let T := (boundedCorrelationTuples m N).filter (fun d => ∀ i, (d i).Coprime W)
  let Q := (squarefreeCorrelationModuli N).filter (fun q => q.Coprime W)
  let B : ℂ := ((W : ℂ) / (Nat.totient W : ℂ)) ^ (shiftValues h).card
  let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
  let main : ℂ := (scale*B) * ∫ y, A y * repeatedCoordinateKernel h y
  have hW : 0 < W := primorial_pos _
  have hEval : |divisorDensity T h f - main.re| ≤ ‖scale*B‖ * ε := by
    have hfourier := hAL h D hD hDle hshift hbound
    have heq := simplex_primorial_density_eq_full_tsum h L σ N W F f hL hN hmatch hSimplex
    change ‖(∑' d : Fin m → ℕ, if ∀ i, (d i).Coprime W then
        ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (primeTupleDensity h d : ℂ)) *
          F (WithLp.toLp 2 (fun i => Real.log (d i) / L)) else 0) - main‖ ≤ ‖scale*B‖ * ε at hfourier
    rw [← heq] at hfourier
    have hre := Complex.abs_re_le_norm ((divisorDensity T h f : ℂ) - main)
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    exact hre.trans hfourier
  apply conditioned_correlation_transfer P Q T h f Y M main.re (‖scale*B‖*ε) W b
    hW hb hbc hY hM ?_ ?_ ?_ ?_ hEval
  · intro d hd
    exact hf d (Finset.mem_filter.mp hd).1
  · intro q hq
    exact ⟨(mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1, (mem_filter.mp hq).2⟩
  · intro d hd
    obtain ⟨hdb,hdc⟩ := Finset.mem_filter.mp hd
    obtain ⟨_,hsf,hprod⟩ := Finset.mem_filter.mp (show d ∈ supportedDivisorTuples _ N from hdb)
    exact ⟨Finset.mem_filter.mpr ⟨correlationModulus_mem_cutoff d hsf hprod,
      correlationModulus_coprime_of_coordinates d W hdc⟩, hsf⟩
  · intro p hp'
    refine ⟨(hp p hp').1, ?_⟩
    intro q hq
    exact (mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).2.trans_lt (hp p hp').2

#print axioms simplex_conditioned_small_radius_correlation
end PrimeShifts
