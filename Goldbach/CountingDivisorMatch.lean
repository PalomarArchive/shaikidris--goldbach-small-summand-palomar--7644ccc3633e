module
public import Goldbach.BoundedDensityTsum
public import Goldbach.RelativeTransfer
public import Goldbach.IntegerGivenWeight
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory PrimeShifts
open scoped Topology SchwartzMap ContDiff

/-- The actual conditioned integer counting average has the compact-test
Fourier main term with vanishing relative error, under the stated geometric,
shift-size, and eventual product-support assumptions. -/
theorem smooth_conditioned_counting_density_relative_divisor_match (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (m : ℕ) (b : ℝ → ℕ) (h : ℝ → Fin m → ℤ) (D : ℝ → ℤ)
    (F : EuclideanSpace ℝ (Fin m) → ℝ)
    (Fc : EuclideanSpace ℝ (Fin m) → ℂ)
    (A : 𝓢((Fin m → ℝ), ℂ)) (hrep : CorrelationDampedRep Fc A)
    (hcont : Continuous F) (hcompact : HasCompactSupport F)
    (hccompact : HasCompactSupport Fc) (hcsmooth : ContDiff ℝ ∞ Fc)
    (hmatch : ∀ᶠ L : ℝ in atTop, ∀ d : Fin m → ℕ,
      (F (WithLp.toLp 2 (fun i => Real.log (d i)/L)) : ℂ) =
        Fc (WithLp.toLp 2 (fun i => Real.log (d i)/L)))
    (hb : ∀ᶠ L : ℝ in atTop, b L < primorial (smallRadiusCutoff L))
    (hSupport : ∀ᶠ L : ℝ in atTop, ∀ d : Fin m → ℕ,
      ⌈Real.exp (σ*L)⌉₊ < (∏ i, d i) →
        Fc (WithLp.toLp 2 (fun i => Real.log (d i)/L)) = 0)
    (hshifts : ∀ᶠ L : ℝ in atTop,
      1 ≤ D L ∧ (D L : ℝ) ≤ Real.exp L ∧ (D L : ℝ) ≤ L^4 ∧
      (∀ i, h L i ≠ 0) ∧ (∀ i, |h L i| ≤ D L)) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ L : ℝ in atTop,
        let W := primorial (smallRadiusCutoff L)
        let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
          (fun n => n % W = b L)
        let T := (boundedCorrelationTuples m ⌈Real.exp (σ*L)⌉₊).filter
          (fun d => ∀ i, (d i).Coprime W)
        let g := fun d : Fin m → ℕ => F (WithLp.toLp 2 (fun i => Real.log (d i)/L))
        let B : ℂ := ((W : ℂ) / (Nat.totient W : ℂ)) ^ (shiftValues (h L)).card
        let scale : ℂ := (L:ℂ)^(-((shiftValues (h L)).card:ℤ))
        let main : ℂ := (scale*B) * ∫ y, A y * repeatedCoordinateKernel (h L) y
        |(∑ n ∈ P, ∑ d ∈ T.filter (fun d => correlationCompatible (h L) d n),
            divisorCoefficient g d) / (P.card:ℝ) - main.re| ≤ ‖scale*B‖ * ε := by
  classical
  have hA := compact_test_integer_small_radius_density_little_o_given Fc A hrep
  let a : ℝ → ℝ := fun L =>
    let W := primorial (smallRadiusCutoff L)
    let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
      (fun n => n % W = b L)
    let T := (boundedCorrelationTuples m ⌈Real.exp (σ*L)⌉₊).filter
      (fun d => ∀ i, (d i).Coprime W)
    let g := fun d : Fin m → ℕ => F (WithLp.toLp 2 (fun i => Real.log (d i)/L))
    (∑ n ∈ P, ∑ d ∈ T.filter (fun d => correlationCompatible (h L) d n),
      divisorCoefficient g d) / (P.card:ℝ)
  let d : ℝ → ℝ := fun L =>
    let W := primorial (smallRadiusCutoff L)
    let T := (boundedCorrelationTuples m ⌈Real.exp (σ*L)⌉₊).filter
      (fun d => ∀ i, (d i).Coprime W)
    let g := fun d : Fin m → ℕ => F (WithLp.toLp 2 (fun i => Real.log (d i)/L))
    ∑ d ∈ T, divisorCoefficient g d * (integerTupleDensity (h L) d:ℝ)
  let z : ℝ → ℂ := fun L => (L:ℂ)^(-((shiftValues (h L)).card:ℤ)) *
    (((primorial (smallRadiusCutoff L) : ℂ) /
      (Nat.totient (primorial (smallRadiusCutoff L)) : ℂ)) ^ (shiftValues (h L)).card)
  let r : ℝ → ℝ := fun L => (z L * ∫ y, A y * repeatedCoordinateKernel (h L) y).re
  let s : ℝ → ℝ := fun L => ‖z L‖
  have hc : Tendsto (fun L => |a L-d L| * L^(m+2)) atTop (𝓝 0) := by
    simpa [a,d] using smooth_conditioned_divisor_error_tendsto_zero σ σ₁ θ τ
      hσ hσσ hστ hτ hτθ hθ m (m+2) b h F hcont hcompact hb
  have hs : ∀ᶠ L : ℝ in atTop, 0 ≤ s L ∧ 1/L^(m+2) ≤ s L := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    exact ⟨norm_nonneg _, goldbach_primorial_scale_lower (h L) (smallRadiusCutoff L) L hL⟩
  have hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop, |d L-r L| ≤ s L*ε := by
    intro ε hε
    filter_upwards [hA ε hε,hSupport,hshifts,hmatch] with L hAL hSL hshL hmatchL
    obtain ⟨hD,hDexp,hDle,hshift,hbound⟩ := hshL
    have hsum := bounded_integer_real_density_eq_tsum Fc (h L) L (smallRadiusCutoff L)
      ⌈Real.exp (σ*L)⌉₊ (fun d => F (WithLp.toLp 2 (fun i => Real.log (d i)/L)))
      (fun d => hmatchL d) hSL
    have happrox := hAL (h L) (D L) hD hDexp hDle hshift hbound
    have hre := Complex.abs_re_le_norm
      ((∑' d : Fin m → ℕ, if ∀ i, (d i).Coprime (primorial (smallRadiusCutoff L)) then
        ((∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ)) * (integerTupleDensity (h L) d : ℂ)) *
          Fc (WithLp.toLp 2 (fun i => Real.log (d i)/L)) else 0) -
        z L * ∫ y, A y * repeatedCoordinateKernel (h L) y)
    simp only [Complex.sub_re] at hre
    have hh := hre.trans happrox
    simpa [d,r,s,z,hsum] using hh
  intro ε hε
  have hh := relative_asymptotic_of_power_counting_error a d r s (m+2) hc hs hd ε hε
  simpa [a,r,s,z] using hh

#print axioms smooth_conditioned_counting_density_relative_divisor_match
end GoldbachEvenClasses
