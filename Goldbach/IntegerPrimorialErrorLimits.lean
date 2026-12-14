module
public import Goldbach.IntegerPrimorialDensityRelative
public import PrimorialErrorLimits
@[expose] public section
namespace GoldbachEvenClasses
open Filter PrimeShifts
open scoped Topology SchwartzMap ContDiff

/-- The primorial density estimate has uniformly vanishing relative error
for every admissible cutoff tending to infinity. -/
theorem compact_test_integer_primorial_density_little_o {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ)
    (hcompact : HasCompactSupport F) (hsmooth : ContDiff ℝ ∞ F)
    (A : ℝ) (hA : 0 ≤ A) (K : ℝ → ℕ) (hK : Tendsto K atTop atTop) :
    ∃ W : 𝓢((Fin m → ℝ), ℂ), ∀ ε : ℝ, 0 < ε →
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin m → ℤ) (D : ℤ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      3 ≤ K L → 1 ≤ Real.log (K L) → K L ≤ ⌈L⌉₊ →
      Real.log (2*(D:ℝ)) ≤ A*(K L) →
      let B : ℂ := ((primorial (K L) : ℂ) / (Nat.totient (primorial (K L)) : ℂ)) ^ (shiftValues h).card
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      ‖(∑' d : Fin m → ℕ, if ∀ i, (d i).Coprime (primorial (K L)) then
        ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (integerTupleDensity h d : ℂ)) *
          F (WithLp.toLp 2 (fun i => Real.log (d i) / L)) else 0) -
        (scale*B) * ∫ y, W y * repeatedCoordinateKernel h y‖ ≤ ‖scale*B‖ * ε := by
  classical
  obtain ⟨W,C₀,C₁,C₂,Cw,T,U,N,hC₀,hC₁,hC₂,hCw,hT,hU,hbound⟩ :=
    compact_test_integer_primorial_density_relative F hcompact hsmooth A hA
  refine ⟨W, ?_⟩
  intro ε hε
  have hlim := primorial_relative_error_tendsto_zero K hK C₀ C₁ C₂ Cw T U N
  have hevent : ∀ᶠ L : ℝ in atTop, Cw*(C₀/Real.log (K L) +
      (C₁+(1+C₀+C₁)*C₂)*(Real.log L)^N/Real.sqrt L) +
      T/Real.sqrt L + U/Real.sqrt L < ε := hlim.eventually (eventually_lt_nhds hε)
  filter_upwards [hbound,hevent] with L hboundL heventL
  intro h D hD hDexp hshift hDbound hK3 hlogK hKL hscale
  exact (hboundL h D (K L) hD hDexp hshift hDbound hK3 hlogK hKL hscale).trans
    (mul_le_mul_of_nonneg_left heventL.le (norm_nonneg _))


#print axioms compact_test_integer_primorial_density_little_o
end GoldbachEvenClasses
