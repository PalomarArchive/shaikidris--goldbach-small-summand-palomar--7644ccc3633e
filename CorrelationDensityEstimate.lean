module
public import CorrelationDensityFourier
public import CorrelationFullIntegral
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- Uniform full-integral estimate for the actual Möbius-weighted divisor
density sum attached to a smooth compact test function. -/
theorem compact_test_density_error_bound {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F) (M : ℕ) :
    ∃ W : 𝓢((Fin m → ℝ), ℂ), ∃ C Kζ A Cs Ct Ck : ℝ, ∃ N Ns : ℕ,
      0 ≤ C ∧ 0 ≤ Kζ ∧ 0 ≤ A ∧ 0 ≤ Cs ∧ 1 ≤ Ct ∧ 0 ≤ Ck ∧
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin m → ℤ) (D : ℤ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      let H : ℝ := C*(Real.log L)^N / Real.sqrt L
      let V : ℝ := Kζ / Real.sqrt L
      let S : ℂ := ∏' p : ℕ, singularPrimeFactor m h p
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      ‖(∑' d : Fin m → ℕ,
        ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (primeTupleDensity h d : ℂ)) *
          F (WithLp.toLp 2 (fun i => Real.log (d i) / L))) -
        (scale*S) * ∫ y, W y * repeatedCoordinateKernel h y‖ ≤
        (‖scale‖ * (H+(Cs*(Real.log L)^Ns+H)*V)) * A +
        (Ct^(2^(m+1) : ℕ) *
          ∫ y, ‖y‖^(2*((2^(m+1) : ℕ)+M)) * ‖W y‖) / L^M +
        ‖scale*S‖ * ((Ck/(Real.sqrt L)^(2*M)) *
          ∫ y, ‖y‖^(2*M) * ‖W y‖ + ‖y‖^(2*M+2^m) * ‖W y‖) := by
  classical
  obtain ⟨W,hW⟩ := compact_test_density_fourier F hcompact hsmooth
  obtain ⟨C,Kζ,A,Cs,Ct,Ck,N,Ns,hC,hK,hA,hCs,hCt,hCk,herr⟩ :=
    divisorFourierSeries_full_error_bound m M volume W
  refine ⟨W,C,Kζ,A,Cs,Ct,Ck,N,Ns,hC,hK,hA,hCs,hCt,hCk,?_⟩
  filter_upwards [herr, eventually_gt_atTop (0:ℝ)] with L herrL hL
  intro h D hD hDexp hshift hbound
  rw [hW h L hL]
  exact herrL h D hD hDexp hshift hbound

#print axioms compact_test_density_error_bound
end PrimeShifts
