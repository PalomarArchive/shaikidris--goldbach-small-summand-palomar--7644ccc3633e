module
public import Goldbach.ManuscriptPaddingRadius
public import Goldbach.ConditionedCutoffError
public import SmallRadiusFullRoundingCost
public import SmallRadiusGeometricCutoff
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter
open PrimeShifts
open scoped Topology

/-- The integer-source cutoff error, after multiplication by any fixed power
of L, tends to zero on the paper's rounded blocks with an exponent margin. -/
theorem integer_cutoff_error_tendsto_zero (σ σ₁ θ τ M : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1) (hM : 0 ≤ M)
    (m k : ℕ) :
    Tendsto (fun L : ℝ =>
      let W := primorial (smallRadiusCutoff L)
      let N := ⌈Real.exp (σ*L)⌉₊
      let Y := roundedFullY θ L
      ((4*(W:ℝ)/(Y:ℝ)) * (M * ((N:ℝ)*(1+Real.log N)^m))) * L^k)
      atTop (𝓝 0) := by
  have hσ2 : σ < 2 := by linarith
  have hbase := rounded_full_modulus_cost_tendsto_zero σ σ₁ θ τ hσ hσσ hτ hτθ hθ hστ (m+k+2)
  have hupper : Tendsto (fun L : ℝ => (4*M*(3:ℝ)^m) *
      (((⌈Real.exp (σ*L)⌉₊:ℕ):ℝ)/(roundedFullY θ L:ℝ) * L^(m+k+2)))
      atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul hbase
  have hlog := exponential_cutoff_log_conditions σ hσ hσ2
  apply squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    dsimp
    positivity
  · filter_upwards [hlog,eventually_ge_atTop (1:ℝ)] with L hg hL
    let W := primorial (smallRadiusCutoff L)
    let N := ⌈Real.exp (σ*L)⌉₊
    let Y := roundedFullY θ L
    have hW : (W:ℝ) ≤ L^2 := manuscript_primorial_le_square L hL
    have hlogN : 1 ≤ Real.log N ∧ Real.log N ≤ 2*L := ⟨hg.2.1,hg.2.2.2⟩
    have hlogbound : 0 ≤ 1+Real.log N := by linarith
    have hlogupper : 1+Real.log N ≤ 3*L := by linarith
    have hp : (1+Real.log N)^m ≤ (3*L)^m :=
      pow_le_pow_left₀ hlogbound hlogupper m
    have hratio : 0 ≤ (N:ℝ)/(Y:ℝ) := by positivity
    have hprod : (W:ℝ)*(1+Real.log N)^m ≤ L^2*(3*L)^m :=
      mul_le_mul hW hp (by positivity) (sq_nonneg L)
    have hscale := mul_le_mul_of_nonneg_right hprod (pow_nonneg (by linarith : 0 ≤ L) k)
    have hscale' := mul_le_mul_of_nonneg_left hscale hratio
    have hscale'' := mul_le_mul_of_nonneg_left hscale' (show 0 ≤ 4*M by positivity)
    dsimp only
    change ((4*(W:ℝ)/(Y:ℝ))*(M*((N:ℝ)*(1+Real.log N)^m)))*L^k ≤
      (4*M*(3:ℝ)^m)*(((N:ℝ)/(Y:ℝ))*L^(m+k+2))
    calc
      _ = (4*M)*(((N:ℝ)/(Y:ℝ))*((W:ℝ)*(1+Real.log N)^m*L^k)) := by ring
      _ ≤ (4*M)*(((N:ℝ)/(Y:ℝ))*(L^2*(3*L)^m*L^k)) := hscale''
      _ = _ := by rw [mul_pow]; ring

/-- On the manuscript's rounded blocks, the actual conditioned divisor
average has an all-powers negligible replacement error, uniformly for any
eventually admissible varying tuple family with bounded real weights. -/
theorem conditioned_divisor_error_tendsto_zero (σ σ₁ θ τ M : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1) (hM : 0 ≤ M)
    (m k : ℕ) (b : ℝ → ℕ) (h : ℝ → Fin m → ℤ)
    (T : ℝ → Finset (Fin m → ℕ)) (F : ℝ → (Fin m → ℕ) → ℝ)
    (hdata : ∀ᶠ L : ℝ in atTop,
      let W := primorial (smallRadiusCutoff L)
      let N := ⌈Real.exp (σ*L)⌉₊
      let Y := roundedFullY θ L
      0 < W ∧ b L < W ∧ 2*W ≤ Y ∧
      (∀ d ∈ T L, 0 < correlationModulus d ∧ (correlationModulus d).Coprime W) ∧
      (∀ d ∈ T L, ∀ i, 1 ≤ d i) ∧
      (∀ d ∈ T L, (∏ i, d i) ≤ N) ∧
      (∀ d ∈ T L, |F L d| ≤ M)) :
    Tendsto (fun L : ℝ =>
      let W := primorial (smallRadiusCutoff L)
      let X := ⌈Real.exp L⌉₊
      let Y := roundedFullY θ L
      let P := (Finset.Ioc X (X+Y)).filter (fun n => n % W = b L)
      |(∑ n ∈ P, ∑ d ∈ (T L).filter (fun d => correlationCompatible (h L) d n), F L d) / (P.card:ℝ) -
        ∑ d ∈ T L, F L d * (integerTupleDensity (h L) d:ℝ)| * L^k)
      atTop (𝓝 0) := by
  have hlim := integer_cutoff_error_tendsto_zero σ σ₁ θ τ M hσ hσσ hστ hτ hτθ hθ hM m k
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    exact mul_nonneg (abs_nonneg _) (pow_nonneg hL _)
  · filter_upwards [hdata,eventually_ge_atTop (0:ℝ)] with L hd hL
    obtain ⟨hw,hb,hy,ht,hpos,hprod,hF⟩ := hd
    have hh := conditioned_divisor_cutoff_error (⌈Real.exp L⌉₊) (roundedFullY θ L)
      (primorial (smallRadiusCutoff L)) (b L) (⌈Real.exp (σ*L)⌉₊)
      (h L) (T L) (F L) M hw hb hy hM ht hpos hprod hF
    exact mul_le_mul_of_nonneg_right hh (pow_nonneg hL _)

#print axioms integer_cutoff_error_tendsto_zero
#print axioms conditioned_divisor_error_tendsto_zero
end GoldbachEvenClasses
