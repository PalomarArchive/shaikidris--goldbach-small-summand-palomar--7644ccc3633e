module
public import Goldbach.IntegerZeroCoefficient
public import Goldbach.IntegerPrimorialPolylog
public import EulerPrimorialTotient
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- Primorial-modified density product on the retained Fourier box, with the
zero-frequency coefficient expressed using W/φ(W) and a uniform tail error. -/
theorem integerPrimorialDensity_fourierBox_totient (m : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C₀ C₁ C₂ : ℝ, ∃ N : ℕ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ᶠ L : ℝ in Filter.atTop,
      ∀ (h : Fin m → ℤ) (y : Fin m → ℝ) (D : ℤ) (K : ℕ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L →
      (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      (∀ i, |y i| ≤ Real.sqrt L) → 3 ≤ K → K ≤ ⌈L⌉₊ →
      Real.log (2*(D:ℝ)) ≤ A*K →
      ∃ e₀ eH eV : ℂ,
        ‖e₀‖ ≤ C₀ / Real.log K ∧
        ‖eH‖ ≤ C₁ * (Real.log L)^N / Real.sqrt L ∧
        ‖eV‖ ≤ C₂ / Real.sqrt L ∧
        (∏' p : ℕ, integerPrimorialDensityFactor m h
          (fun i => (1 + Complex.I * (y i : ℂ)) / (L : ℂ)) (primeCutoff K) p) =
          (((primorial K : ℂ) / (Nat.totient (primorial K) : ℂ)) ^
              (shiftValues h).card * (1+e₀) + eH) *
            (((L : ℂ)^(-((shiftValues h).card : ℤ)) *
              ∏ V ∈ shiftSubsetFamily h,
                (∑ i ∈ V, (1 + Complex.I * (y i : ℂ))) ^ (-((-1 : ℤ)^V.card))) *
                  (1 + eV)) := by
  classical
  obtain ⟨C₁, C₂, N, hC₁, hC₂, hbox⟩ := integerPrimorialDensity_fourierBox_polylog m
  obtain ⟨C₀, hC₀, hcoeff⟩ := integer_primorial_zero_coefficient_estimate m A hA
  refine ⟨C₀, C₁, C₂, N, hC₀, hC₁, hC₂, ?_⟩
  filter_upwards [hbox] with L hboxL
  intro h y D K hD hDexp hshift hDshift hy hK hKL hscale
  have hS (p : ℕ) (hp : p ∈ primeCutoff K) : p.Prime ∧ p ≤ ⌈L⌉₊ := by
    have hp' : p.Prime ∧ p ≤ K := by simpa [primeCutoff, and_comm] using hp
    exact ⟨hp'.1, hp'.2.trans hKL⟩
  obtain ⟨eH, eV, heq, heH, heV⟩ := hboxL h y D (primeCutoff K) hD hDexp hS hshift hDshift hy
  obtain ⟨e₀, he₀, heq₀⟩ := hcoeff h D K hshift hD hDshift hK hscale
  rw [primorialDensityRatio_eq_totient] at heq₀
  rw [heq₀] at heq
  exact ⟨e₀, eH, eV, he₀, heH, heV, heq⟩


#print axioms integerPrimorialDensity_fourierBox_totient
end GoldbachEvenClasses
