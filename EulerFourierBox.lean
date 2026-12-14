module
public import EulerDensityProduct
@[expose] public section

namespace PrimeShifts
open scoped Topology

/-- The retained Fourier box has normalized coordinate size at most
2/sqrt L when L≥1. -/
theorem fourierBox_scaled_radius (L : ℝ) (hL : 1 ≤ L) :
    (1 + Real.sqrt L) / L ≤ 2 / Real.sqrt L := by
  have hL0 : 0 < L := by linarith
  have hs0 : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
  have hs1 : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr hL
  have hsq : (Real.sqrt L)^2 = L := Real.sq_sqrt hL0.le
  apply (div_le_div_iff₀ hL0 hs0).2
  nlinarith

/-- Frequencies |y|≤sqrt L give |1+iy|≤1+sqrt L. -/
theorem fourier_coordinate_bound (L y : ℝ) (_hL : 0 ≤ L) (hy : |y| ≤ Real.sqrt L) :
    ‖1 + Complex.I * (y : ℂ)‖ ≤ 1 + Real.sqrt L := by
  have ht := norm_add_le (1 : ℂ) (Complex.I * (y : ℂ))
  have hn : ‖Complex.I * (y : ℂ)‖ = |y| := by
    rw [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
  rw [norm_one, hn] at ht
  linarith

/-- Uniform O(L^(-1/2)) normalization error for the comparison product on
the retained Fourier box, with its pole-neighborhood conditions explicit. -/
theorem paperComparison_fourierBox_bound (m : ℕ) :
    ∃ r C K : ℝ, 0 < r ∧ 0 ≤ C ∧ 0 ≤ K ∧
      ∀ (h : Fin m → ℤ) (y : Fin m → ℝ) (L : ℝ),
      1 ≤ L → (∀ i, |y i| ≤ Real.sqrt L) →
      (m : ℝ) * ((1 + Real.sqrt L) / L) < r →
      C * ((m : ℝ) * ((1 + Real.sqrt L) / L)) ≤ 1 / 2 →
      ∃ error : ℂ,
        (∏' p : Nat.Primes, paperComparisonFactor m h p.1
          (fun i => (1 + Complex.I * (y i : ℂ)) / (L : ℂ))) =
          ((L : ℂ)^(-((shiftValues h).card : ℤ)) *
            ∏ V ∈ shiftSubsetFamily h,
              (∑ i ∈ V, (1 + Complex.I * (y i : ℂ))) ^ (-((-1 : ℤ)^V.card))) *
                (1 + error) ∧
        ‖error‖ ≤ K / Real.sqrt L := by
  obtain ⟨r, C, hr, hC, hc⟩ := paperComparison_scaled_kernel m
  let B : ℝ := (2 : ℝ)^m * (4 * C * m)
  let K : ℝ := B * Real.exp B
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK : 0 ≤ K := mul_nonneg hB (Real.exp_pos _).le
  refine ⟨r, C, K, hr, hC, hK, ?_⟩
  intro h y L hL hy hrange hsmall
  have hL0 : 0 < L := by linarith
  have hsqrt : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
  have hsqrt1 : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr hL
  let ρ := 1 + Real.sqrt L
  let u := fun i => 1 + Complex.I * (y i : ℂ)
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hu (i : Fin m) : 0 < (u i).re := by dsimp [u]; simp
  have hnorm (i : Fin m) : ‖u i‖ ≤ ρ := fourier_coordinate_bound L (y i) hL0.le (hy i)
  obtain ⟨error, heq, herr⟩ := hc h u L ρ hL0 hρ hu hnorm hrange hsmall
  refine ⟨error, heq, ?_⟩
  let x : ℝ := (2 : ℝ)^m * (2 * C * ((m : ℝ) * (ρ / L)))
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx : x ≤ B / Real.sqrt L := by
    have hh := fourierBox_scaled_radius L hL
    dsimp [x, B]
    have hcoef : 0 ≤ (2 : ℝ)^m * (2 * C * m) := by positivity
    have hh' := mul_le_mul_of_nonneg_left hh hcoef
    convert hh' using 1 <;> ring
  have hdiv : B / Real.sqrt L ≤ B := (div_le_self hB hsqrt1)
  have hexp : Real.exp x ≤ Real.exp B := Real.exp_le_exp.mpr (hx.trans hdiv)
  have hb := mul_le_mul hx hexp (Real.exp_pos _).le (by positivity : 0 ≤ B / Real.sqrt L)
  have he : ‖error‖ ≤ x * Real.exp x := herr
  calc
    _ ≤ x * Real.exp x := he
    _ ≤ (B / Real.sqrt L) * Real.exp B := hb
    _ = K / Real.sqrt L := by dsimp [K]; ring

/-- On all sufficiently large Fourier boxes, the comparison product has
the manuscript's scaled kernel and a uniform O(L^(-1/2)) relative error. -/
theorem paperComparison_fourierBox_eventually (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ L : ℝ in Filter.atTop,
      ∀ (h : Fin m → ℤ) (y : Fin m → ℝ), (∀ i, |y i| ≤ Real.sqrt L) →
      ∃ error : ℂ,
        (∏' p : Nat.Primes, paperComparisonFactor m h p.1
          (fun i => (1 + Complex.I * (y i : ℂ)) / (L : ℂ))) =
          ((L : ℂ)^(-((shiftValues h).card : ℤ)) *
            ∏ V ∈ shiftSubsetFamily h,
              (∑ i ∈ V, (1 + Complex.I * (y i : ℂ))) ^ (-((-1 : ℤ)^V.card))) *
                (1 + error) ∧
        ‖error‖ ≤ K / Real.sqrt L := by
  open Filter in
  obtain ⟨r, C, K, hr, hC, hK, hc⟩ := paperComparison_fourierBox_bound m
  refine ⟨K, hK, ?_⟩
  have hrate : Tendsto (fun L : ℝ => (2 * (m : ℝ)) / Real.sqrt L) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul (2 * (m : ℝ))
  have hrange : ∀ᶠ L : ℝ in atTop, (2 * (m : ℝ)) / Real.sqrt L < r :=
    hrate.eventually (Iio_mem_nhds hr)
  have hsmall : ∀ᶠ L : ℝ in atTop, C * ((2 * (m : ℝ)) / Real.sqrt L) < 1 / 2 := by
    have hh := hrate.const_mul C
    have ht : C * 0 < 1 / 2 := by norm_num
    simpa only [mul_zero] using hh.eventually (Iio_mem_nhds ht)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hrange, hsmall] with L hL hrange hsmall
  intro h y hy
  have hmajor : (m : ℝ) * ((1 + Real.sqrt L) / L) ≤ (2 * (m : ℝ)) / Real.sqrt L := by
    have hh := mul_le_mul_of_nonneg_left (fourierBox_scaled_radius L hL)
      (show 0 ≤ (m : ℝ) by positivity)
    convert hh using 1
    ring
  apply hc h y L hL hy (hmajor.trans_lt hrange)
  exact (mul_le_mul_of_nonneg_left hmajor hC).trans (le_of_lt hsmall)

#print axioms paperComparison_fourierBox_eventually
#print axioms fourierBox_scaled_radius
#print axioms fourier_coordinate_bound
#print axioms paperComparison_fourierBox_bound
end PrimeShifts
