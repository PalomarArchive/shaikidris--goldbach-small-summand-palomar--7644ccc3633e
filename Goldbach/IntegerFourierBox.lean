module
public import Goldbach.IntegerPrimorialFactorization
public import EulerPrimorialFourierBox
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter PrimeShifts
open scoped Topology

/-- The actual density Euler product on the retained Fourier box equals
its zero-frequency quotient product plus an explicit uniform error, times the
paper's scaled kernel with an O(L^(-1/2)) relative zeta error. -/
theorem integerPrimorialDensity_fourierBox_explicit (m : ℕ) :
    ∃ A B C J M U C₀ Kζ : ℝ,
      0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ J ∧ 0 ≤ M ∧ 0 < U ∧ 0 ≤ C₀ ∧ 0 ≤ Kζ ∧
      ∀ᶠ L : ℝ in atTop,
      ∀ (h : Fin m → ℤ) (y : Fin m → ℝ) (D : ℤ) (K : ℕ) (S : Finset ℕ),
      1 ≤ D → 2 ≤ K → (∀ p ∈ S, p.Prime ∧ p ≤ K) → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      (∀ i, |y i| ≤ Real.sqrt L) →
      let δ := (1 + Real.sqrt L) / L
      let Tail : ℝ := ((m + 1)^2 : ℕ) * Real.log (2 * (D : ℝ)) / K
      let R : ℝ := Real.log (Real.log K) + C₀ + Tail / Real.log K
      let W : ℝ := Real.log K * (Real.log (Real.log K) + C₀) + Tail
      ∃ eH eV : ℂ,
        (∏' p : ℕ, integerPrimorialDensityFactor m h
          (fun i => (1 + Complex.I * (y i : ℂ)) / (L : ℂ)) S p) =
          ((∏' p : ℕ, integerPrimorialQuotientFactor m h (fun _ => 0) S p) + eH) *
            (((L : ℂ)^(-((shiftValues h).card : ℤ)) *
              ∏ V ∈ shiftSubsetFamily h,
                (∑ i ∈ V, (1 + Complex.I * (y i : ℂ))) ^ (-((-1 : ℤ)^V.card))) *
                  (1 + eV)) ∧
        ‖eH‖ ≤ ((A * δ * (Real.log K * (1 + Real.log K)) + B / K) *
          Real.exp (2 * C)) * Real.exp (7 * (2 : ℝ)^m * R) +
          U * ((J * δ * W) * Real.exp (M * R)) ∧
        ‖eV‖ ≤ Kζ / Real.sqrt L := by
  obtain ⟨A, B, C, J, M, U, C₀, hA, hB, hC, hJ, hM, hU, hC₀, hquot⟩ :=
    integerPrimorialQuotient_product_explicit_bound m
  obtain ⟨Kζ, hKζ, hkernel⟩ := paperComparison_fourierBox_eventually m
  refine ⟨A, B, C, J, M, U, C₀, Kζ, hA, hB, hC, hJ, hM, hU, hC₀, hKζ, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hkernel] with L hL hkernelL
  intro h y D K S hD hK hS hshift hDshift hy
  have hL0 : 0 < L := by linarith
  let u : Fin m → ℂ := fun i => 1 + Complex.I * (y i : ℂ)
  let s : Fin m → ℂ := fun i => u i / (L : ℂ)
  let δ : ℝ := (1 + Real.sqrt L) / L
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hs (i : Fin m) : 0 < (s i).re := by
    dsimp [s, u]
    rw [Complex.div_ofReal_re]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
    positivity
  have hnorm (i : Fin m) : ‖s i‖ ≤ δ := by
    dsimp [s, δ]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0]
    exact div_le_div_of_nonneg_right (fourier_coordinate_bound L (y i) hL0.le (hy i)) hL0.le
  have hH := hquot h s δ D K S hδ hD hK hS hshift hDshift (fun i => (hs i).le) hnorm
  obtain ⟨eV, hVeq, hVbound⟩ := hkernelL h y hy
  let eH : ℂ := (∏' p : ℕ, integerPrimorialQuotientFactor m h s S p) -
    (∏' p : ℕ, integerPrimorialQuotientFactor m h (fun _ => 0) S p)
  refine ⟨eH, eV, ?_, hH, hVbound⟩
  have hE := (integerPrimorialDensityFactor_hasProd m h s S hshift hs).tprod_eq
  have hV := (paperComparisonFactor_hasProd m h s hs).tprod_eq
  change (∏' p : Nat.Primes, paperComparisonFactor m h p.1 s) = _ at hVeq
  rw [hVeq] at hV
  rw [← hV] at hE
  have heH : (∏' p : ℕ, integerPrimorialQuotientFactor m h s S p) =
      (∏' p : ℕ, integerPrimorialQuotientFactor m h (fun _ => 0) S p) + eH := by dsimp [eH]; ring
  rw [heH] at hE
  exact hE


#print axioms integerPrimorialDensity_fourierBox_explicit
end GoldbachEvenClasses
