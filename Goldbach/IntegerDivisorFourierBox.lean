module
public import Goldbach.IntegerPrimorialTotient
public import Goldbach.IntegerPrimorialDensity
public import CorrelationPrimorialFourierBox
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter PrimeShifts
open scoped Topology

/-- The actual divisor-density series restricted to coordinates coprime to
W has the uniform primorial Euler/zeta evaluation on the retained box. This
precedes Fourier inversion and the prime-progression replacement. -/
theorem integerPrimorialDivisorSeries_fourierBox (m : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C₀ C₁ C₂ : ℝ, ∃ N : ℕ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ᶠ L : ℝ in atTop,
      ∀ (h : Fin m → ℤ) (y : Fin m → ℝ) (D : ℤ) (K : ℕ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L →
      (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      (∀ i, |y i| ≤ Real.sqrt L) → 3 ≤ K → K ≤ ⌈L⌉₊ →
      Real.log (2*(D:ℝ)) ≤ A*K →
      ∃ e₀ eH eV : ℂ,
        ‖e₀‖ ≤ C₀ / Real.log K ∧
        ‖eH‖ ≤ C₁ * (Real.log L)^N / Real.sqrt L ∧
        ‖eV‖ ≤ C₂ / Real.sqrt L ∧
        (∑' d : Fin m → ℕ,
          if ∀ i, (d i).Coprime (primorial K) then
            integerDivisorFourierTerm h (fun i => (1 + Complex.I * (y i : ℂ)) / (L : ℂ)) d
          else 0) =
          (((primorial K : ℂ) / (Nat.totient (primorial K) : ℂ)) ^
              (shiftValues h).card * (1+e₀) + eH) *
            (((L : ℂ)^(-((shiftValues h).card : ℤ)) *
              ∏ V ∈ shiftSubsetFamily h,
                (∑ i ∈ V, (1 + Complex.I * (y i : ℂ))) ^ (-((-1 : ℤ)^V.card))) *
                  (1 + eV)) := by
  classical
  obtain ⟨C₀, C₁, C₂, N, hC₀, hC₁, hC₂, hbox⟩ := integerPrimorialDensity_fourierBox_totient m A hA
  refine ⟨C₀, C₁, C₂, N, hC₀, hC₁, hC₂, ?_⟩
  filter_upwards [hbox, eventually_ge_atTop (1:ℝ)] with L hboxL hL
  intro h y D K hD hDexp hshift hDshift hy hK hKL hscale
  have hL0 : 0 < L := by linarith
  let s : Fin m → ℂ := fun i => (1 + Complex.I * (y i : ℂ)) / (L : ℂ)
  have hσ : 0 < (1:ℝ)/L := one_div_pos.mpr hL0
  have hs (i : Fin m) : (1:ℝ)/L ≤ (s i).re := by
    dsimp [s]
    rw [Complex.div_ofReal_re]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
    exact le_rfl
  have hS (p : ℕ) (hp : p ∈ primeCutoff K) : p.Prime := (Finset.mem_filter.mp hp).2
  have hid := integerPrimorialDivisorFourierTerm_tsum_eq_euler h s (primeCutoff K) hS (1/L) hσ hs
  obtain ⟨e₀, eH, eV, he₀, heH, heV, heq⟩ :=
    hboxL h y D K hD hDexp hshift hDshift hy hK hKL hscale
  refine ⟨e₀, eH, eV, he₀, heH, heV, ?_⟩
  change (∑' d, if ∀ i, (d i).Coprime (primorial K) then integerDivisorFourierTerm h s d else 0) = _
  simp_rw [← integerPrimorialDivisorFourierTerm_eq_coprime]
  rw [hid]
  exact heq


#print axioms integerPrimorialDivisorSeries_fourierBox
end GoldbachEvenClasses
