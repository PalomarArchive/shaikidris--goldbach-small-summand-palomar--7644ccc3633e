module
public import CorrelationPrimorialDensity
public import PrimorialFullIntegral
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- Uniform full-integral estimate for the actual Möbius-weighted divisor
density sum attached to a smooth compact test function. -/
theorem compact_test_primorial_density_error_bound {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F)
    (M : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ W : 𝓢((Fin m → ℝ), ℂ), ∃ C₀ C₁ C₂ Cw Ct Ck : ℝ, ∃ N : ℕ,
      0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ Cw ∧ 1 ≤ Ct ∧ 0 ≤ Ck ∧
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin m → ℤ) (D : ℤ) (K : ℕ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      3 ≤ K → K ≤ ⌈L⌉₊ → Real.log (2*(D:ℝ)) ≤ A*K →
      let E : ℝ := C₀ / Real.log K
      let H : ℝ := C₁ * (Real.log L)^N / Real.sqrt L
      let V : ℝ := C₂ / Real.sqrt L
      let B : ℂ := ((primorial K : ℂ) / (Nat.totient (primorial K) : ℂ)) ^ (shiftValues h).card
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      ‖(∑' d : Fin m → ℕ, if ∀ i, (d i).Coprime (primorial K) then
        ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (primeTupleDensity h d : ℂ)) *
          F (WithLp.toLp 2 (fun i => Real.log (d i) / L)) else 0) -
        (scale*B) * ∫ y, W y * repeatedCoordinateKernel h y‖ ≤
        (‖scale‖ * (‖B‖*E+H+(‖B‖*(1+E)+H)*V)) * Cw +
        (Ct^(2^(m+1) : ℕ) *
          ∫ y, ‖y‖^(2*((2^(m+1) : ℕ)+M)) * ‖W y‖) / L^M +
        ‖scale*B‖ * ((Ck/(Real.sqrt L)^(2*M)) *
          ∫ y, ‖y‖^(2*M) * ‖W y‖ + ‖y‖^(2*M+2^m) * ‖W y‖) := by
  classical
  obtain ⟨W,hW⟩ := compact_test_primorial_density_fourier F hcompact hsmooth
  obtain ⟨C₀,C₁,C₂,Cw,Ct,Ck,N,hC₀,hC₁,hC₂,hCw,hCt,hCk,herr⟩ :=
    primorialDivisorSeries_full_error_bound m M A hA volume W
  refine ⟨W,C₀,C₁,C₂,Cw,Ct,Ck,N,hC₀,hC₁,hC₂,hCw,hCt,hCk,?_⟩
  filter_upwards [herr, eventually_gt_atTop (0:ℝ)] with L herrL hL
  intro h D K hD hDexp hshift hbound hK hKL hscale
  rw [hW h L K hL]
  simp_rw [← primorialDivisorFourierTerm_eq_coprime]
  exact herrL h D K hD hDexp hshift hbound hK hKL hscale

#print axioms compact_test_primorial_density_error_bound
end PrimeShifts
