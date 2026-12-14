module
public import CorrelationAbsoluteGlobal
public import EulerPolylog
@[expose] public section

namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- The actual absolutely convergent divisor-density series has the paper's
uniform Euler/zeta evaluation on the retained Fourier box. This is before
Fourier inversion and before the prime-progression replacement. -/
theorem divisorFourierSeries_fourierBox (m : ℕ) :
    ∃ C Kζ : ℝ, ∃ N : ℕ, 0 ≤ C ∧ 0 ≤ Kζ ∧
      ∀ᶠ L : ℝ in atTop,
      ∀ (h : Fin m → ℤ) (y : Fin m → ℝ) (D : ℤ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L →
      (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      (∀ i, |y i| ≤ Real.sqrt L) →
      ∃ eH eV : ℂ,
        (∑' d : Fin m → ℕ, divisorFourierTerm h
          (fun i => (1 + Complex.I * (y i : ℂ)) / (L : ℂ)) d) =
          ((∏' p : ℕ, singularPrimeFactor m h p) + eH) *
            (((L : ℂ)^(-((shiftValues h).card : ℤ)) *
              ∏ V ∈ shiftSubsetFamily h,
                (∑ i ∈ V, (1 + Complex.I * (y i : ℂ))) ^ (-((-1 : ℤ)^V.card))) *
                  (1 + eV)) ∧
        ‖eH‖ ≤ C * (Real.log L)^N / Real.sqrt L ∧
        ‖eV‖ ≤ Kζ / Real.sqrt L := by
  obtain ⟨C, Kζ, N, hC, hKζ, hbox⟩ := paperDensity_fourierBox_polylog m
  refine ⟨C, Kζ, N, hC, hKζ, ?_⟩
  filter_upwards [hbox, eventually_ge_atTop (1:ℝ)] with L hboxL hL
  intro h y D hD hDexp hshift hDshift hy
  have hL0 : 0 < L := by linarith
  let s : Fin m → ℂ := fun i => (1 + Complex.I * (y i : ℂ)) / (L : ℂ)
  have hσ : 0 < (1:ℝ)/L := one_div_pos.mpr hL0
  have hs (i : Fin m) : (1:ℝ)/L ≤ (s i).re := by
    dsimp [s]
    rw [Complex.div_ofReal_re]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
    exact le_rfl
  have hid := divisorFourierTerm_tsum_eq_euler h s (1/L) hσ hs hshift
  obtain ⟨eH, eV, heq, heH, heV⟩ := hboxL h y D hD hDexp hshift hDshift hy
  refine ⟨eH, eV, ?_, heH, heV⟩
  change (∑' d, divisorFourierTerm h s d) = _
  rw [hid]
  exact heq

#print axioms divisorFourierSeries_fourierBox
end PrimeShifts
