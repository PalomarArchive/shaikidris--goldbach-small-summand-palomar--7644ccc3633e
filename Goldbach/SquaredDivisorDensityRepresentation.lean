module
public import Goldbach.SquaredDivisorDensityLimit
public import Goldbach.SquaredDivisorKernel
public import Goldbach.SquaredDivisorTupleRounding
@[expose] public section

/-! # The Fourier density of the actual cutoff and its fixed-class restriction -/

namespace Goldbach

open Finset MeasureTheory PrimeShifts GoldbachEvenClasses
open scoped SchwartzMap

/-- Removing the divisors with a common prime with `Q` gives the density
used in a reduced fixed residue class. The unrestricted case uses `Q = 1`. -/
noncomputable def coprimeLogarithmicDivisorCoeff (χ : ℝ → ℝ) (R : ℝ) (Q d : ℕ) : ℝ :=
  if d.Coprime Q then logarithmicDivisorCoeff χ R d else 0

/-- The infinite Fourier-side expression contains exactly the finitely
supported divisor terms of the chosen squared weight. -/
theorem truncatedDivisorTupleDensity_eq_logarithmicSeries {m : ℕ}
    (χ : ℝ → ℝ) (hχ : ∀ t, 1 < t → χ t = 0) {R : ℝ} (hR : 1 < R)
    (h : Fin m → ℤ) (Q : ℕ) :
    (truncatedDivisorTupleDensity h ⌊R⌋₊ (coprimeLogarithmicDivisorCoeff χ R Q) : ℂ) =
      ∑' d : Fin m → ℕ, if ∀ i, (d i).Coprime Q then
        ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (integerTupleDensity h d : ℂ)) *
          squaredDivisorTest m χ (WithLp.toLp 2 (fun i => Real.log (d i) / Real.log R)) else 0 := by
  classical
  let maskedCoeff := coprimeLogarithmicDivisorCoeff χ R Q
  let T := Fintype.piFinset (fun _ : Fin m => Icc 1 ⌊R⌋₊)
  have hTerm (d : Fin m → ℕ) :
      (if ∀ i, (d i).Coprime Q then
        ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (integerTupleDensity h d : ℂ)) *
          squaredDivisorTest m χ (WithLp.toLp 2 (fun i => Real.log (d i) / Real.log R)) else 0) =
      (∏ i, (maskedCoeff (d i) : ℂ)) * (integerTupleDensity h d : ℂ) := by
    by_cases hc : ∀ i, (d i).Coprime Q
    · rw [ite_eq_left hc]
      have hCoeff (i : Fin m) : (maskedCoeff (d i):ℂ) =
          ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ) *
            (χ (Real.log (d i) / Real.log R) : ℂ) := by
        unfold maskedCoeff coprimeLogarithmicDivisorCoeff
        rw [if_pos (hc i),logarithmicDivisorCoeff]
        push_cast <;> rfl
      simp_rw [hCoeff]
      rw [prod_mul_distrib]
      change _ * _ * (∏ i, (χ (Real.log (d i) / Real.log R) : ℂ)) = _
      ring
    · rw [ite_eq_right hc]
      obtain ⟨i, hi⟩ := not_forall.mp hc
      rw [prod_eq_zero (mem_univ i) (by simp [maskedCoeff, coprimeLogarithmicDivisorCoeff, hi]), zero_mul]
  simp_rw [hTerm]
  rw [tsum_eq_sum (s := T)]
  · unfold truncatedDivisorTupleDensity
    push_cast <;> rfl
  · intro d hd
    have hfail : ∃ i, d i ∉ Icc 1 ⌊R⌋₊ := not_forall.mp (fun hh => hd (Fintype.mem_piFinset.mpr hh))
    obtain ⟨i, hi⟩ := hfail
    have hz : maskedCoeff (d i) = 0 := by
      have hi' : d i = 0 ∨ ⌊R⌋₊ < d i := by
        rw [mem_Icc] at hi
        omega
      rcases hi' with hi₀ | hiD
      · simp [maskedCoeff, coprimeLogarithmicDivisorCoeff, logarithmicDivisorCoeff, hi₀]
      · simp [maskedCoeff, coprimeLogarithmicDivisorCoeff, logarithmicDivisorCoeff_eq_zero_of_cutoff χ hR hχ hiD]
    rw [prod_eq_zero (mem_univ i) (by simp [hz]), zero_mul]

/-- The same Schwartz weight can be used in the complete density and in
the D.2 evaluation of its main coefficient. -/
theorem truncatedDivisorTupleDensity_fourier_given {m : ℕ}
    (χ : ℝ → ℝ) (hχ : ∀ t, 1 < t → χ t = 0) (W : 𝓢((Fin m → ℝ), ℂ))
    (hW : CorrelationDampedRep (squaredDivisorTest m χ) W)
    {R : ℝ} (hR : 1 < R) (h : Fin m → ℤ) (K : ℕ) :
    (truncatedDivisorTupleDensity h ⌊R⌋₊ (coprimeLogarithmicDivisorCoeff χ R (_root_.primorial K)) : ℂ) =
      ∫ y, W y * (∑' d : Fin m → ℕ, integerPrimorialDivisorFourierTerm h
        (fun i => (1+Complex.I*(y i:ℂ))/(Real.log R:ℂ)) (primeCutoff K) d) := by
  rw [truncatedDivisorTupleDensity_eq_logarithmicSeries χ hχ hR h]
  rw [compact_test_integer_primorial_density_fourier_given (squaredDivisorTest m χ) W hW
    h (Real.log R) K (Real.log_pos hR)]
  simp only [integerPrimorialDivisorFourierTerm_eq_coprime]

end Goldbach
