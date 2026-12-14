module
public import PrimorialDensityRelative
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section
namespace PrimeShifts
open Filter
open scoped Topology SchwartzMap ContDiff

/-- Every fixed logarithmic power is negligible against sqrt L. -/
theorem tendsto_log_pow_div_sqrt (N : ℕ) :
    Tendsto (fun L : ℝ => (Real.log L)^N / Real.sqrt L) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (N:ℝ) (show (0:ℝ) < (1/2:ℝ) by norm_num)).tendsto_div_nhds_zero
  simpa only [Real.rpow_natCast, Real.sqrt_eq_rpow] using h

/-- For any cutoff tending to infinity, the full primorial relative error
bound tends to zero. -/
theorem primorial_relative_error_tendsto_zero
    (K : ℝ → ℕ) (hK : Tendsto K atTop atTop)
    (C₀ C₁ C₂ Cw T U : ℝ) (N : ℕ) :
    Tendsto (fun L : ℝ => Cw*(C₀/Real.log (K L) +
      (C₁+(1+C₀+C₁)*C₂)*(Real.log L)^N/Real.sqrt L) +
      T/Real.sqrt L + U/Real.sqrt L) atTop (𝓝 0) := by
  have hkreal : Tendsto (fun L => (K L:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK
  have hlog : Tendsto (fun L => Real.log (K L:ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hkreal
  have hinv : Tendsto (fun L => (Real.log (K L:ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hlog
  have hKterm : Tendsto (fun L => C₀ / Real.log (K L:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
  have hlogterm : Tendsto (fun L : ℝ => (C₁+(1+C₀+C₁)*C₂)*(Real.log L)^N/Real.sqrt L) atTop (𝓝 0) := by
    have hh : Tendsto (fun L : ℝ => (C₁+(1+C₀+C₁)*C₂) * ((Real.log L)^N/Real.sqrt L)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (tendsto_log_pow_div_sqrt N) : Tendsto (fun L : ℝ => (C₁+(1+C₀+C₁)*C₂) * ((Real.log L)^N/Real.sqrt L)) atTop (𝓝 ((C₁+(1+C₀+C₁)*C₂)*0)))
    convert hh using 1 <;> ext L <;> ring
  have hsqrt : Tendsto (fun L : ℝ => 1/Real.sqrt L) atTop (𝓝 0) := by
    simpa using tendsto_log_pow_div_sqrt 0
  have hTterm : Tendsto (fun L : ℝ => T/Real.sqrt L) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds.mul hsqrt : Tendsto (fun L : ℝ => T * (1/Real.sqrt L)) atTop (𝓝 (T*0)))
  have hUterm : Tendsto (fun L : ℝ => U/Real.sqrt L) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds.mul hsqrt : Tendsto (fun L : ℝ => U * (1/Real.sqrt L)) atTop (𝓝 (U*0)))
  simpa using ((tendsto_const_nhds.mul (hKterm.add hlogterm)).add hTterm).add hUterm

/-- The primorial density estimate has uniformly vanishing relative error
for every admissible cutoff tending to infinity. -/
theorem compact_test_primorial_density_little_o {m : ℕ}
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
        ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (primeTupleDensity h d : ℂ)) *
          F (WithLp.toLp 2 (fun i => Real.log (d i) / L)) else 0) -
        (scale*B) * ∫ y, W y * repeatedCoordinateKernel h y‖ ≤ ‖scale*B‖ * ε := by
  classical
  obtain ⟨W,C₀,C₁,C₂,Cw,T,U,N,hC₀,hC₁,hC₂,hCw,hT,hU,hbound⟩ :=
    compact_test_primorial_density_relative F hcompact hsmooth A hA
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

#print axioms compact_test_primorial_density_little_o

#print axioms tendsto_log_pow_div_sqrt
#print axioms primorial_relative_error_tendsto_zero
end PrimeShifts
