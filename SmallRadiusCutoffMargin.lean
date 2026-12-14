module
public import SmallRadiusMoment
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The small-radius primorial is absorbed by every fixed exponential
margin. -/
theorem small_radius_primorial_subexponential (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop,
      (primorial (smallRadiusCutoff L):ℝ) ≤ Real.exp (δ*L) := by
  have hlog : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have hsmall : ∀ᶠ L : ℝ in atTop, Real.log L / L < δ/3 :=
    hlog.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hsmall,eventually_ge_atTop (1:ℝ)] with L hlogL hL
  have hLpos : 0 < L := by linarith
  have hlog' := (div_lt_iff₀ hLpos).mp hlogL
  have hW := small_radius_primorial_le_cube L hL
  have hpow : L^3 ≤ Real.exp (δ*L) := by
    have heq : L^3 = Real.exp (3*Real.log L) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hLpos]
      norm_num
    rw [heq]
    apply Real.exp_le_exp.mpr
    linarith
  exact hW.trans hpow

/-- If the combined divisor cutoff has exponent σ, then adjoining the
small-radius primorial stays below any exponent σ' > σ. -/
theorem small_radius_conditioned_modulus_cutoff (σ σ' : ℝ) (hσ : σ < σ') :
    ∀ᶠ L : ℝ in atTop, ∀ N : ℕ,
      ((N*N:ℕ):ℝ) ≤ Real.exp (σ*L) →
      ((N*N*primorial (smallRadiusCutoff L):ℕ):ℝ) ≤ Real.exp (σ'*L) := by
  have hδ : 0 < σ'-σ := by linarith
  filter_upwards [small_radius_primorial_subexponential (σ'-σ) hδ] with L hW
  intro N hN
  have hmul := mul_le_mul hN hW (by positivity : (0:ℝ) ≤ (primorial (smallRadiusCutoff L):ℝ))
    (Real.exp_pos _).le
  have heq : Real.exp (σ*L) * Real.exp ((σ'-σ)*L) = Real.exp (σ'*L) := by
    rw [← Real.exp_add]
    congr 1 <;> ring
  simpa only [Nat.cast_mul, heq] using hmul

/-- Taking the ceiling of the larger exponential cutoff yields a natural
number covering every conditioned divisor modulus. -/
theorem small_radius_conditioned_natural_cutoff (σ σ' : ℝ) (hσ : σ < σ') :
    ∀ᶠ L : ℝ in atTop, ∀ N : ℕ,
      ((N*N:ℕ):ℝ) ≤ Real.exp (σ*L) →
      N*N*primorial (smallRadiusCutoff L) ≤ ⌈Real.exp (σ'*L)⌉₊ := by
  filter_upwards [small_radius_conditioned_modulus_cutoff σ σ' hσ] with L hL
  intro N hN
  have h := (hL N hN).trans (Nat.le_ceil _)
  exact_mod_cast h

#print axioms small_radius_primorial_subexponential
#print axioms small_radius_conditioned_modulus_cutoff
#print axioms small_radius_conditioned_natural_cutoff
end PrimeShifts
