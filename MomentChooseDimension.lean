module
public import MomentMarkedAggregate
@[expose] public section
namespace PrimeShifts
open Filter
open scoped Topology

/-- For fixed test data the cancellation and geometric tail coefficient
vanishes as the truncation dimension tends to infinity. -/
theorem cancellation_coefficient_tendsto_zero (E C B s I : ℝ) :
    Tendsto (fun M : ℕ => E * (C * (((B / ((M:ℝ)*s))*I)^2 + (1/2:ℝ)^(M/2))))
      atTop (𝓝 0) := by
  have hinv : Tendsto (fun M : ℕ => ((M:ℝ)⁻¹)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp
      tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun M : ℕ => ((B / ((M:ℝ)*s))*I)^2) atTop (𝓝 0) := by
    have hh : Tendsto (fun M : ℕ => (B * s⁻¹ * I) * ((M:ℝ)⁻¹)) atTop (𝓝 0) := by
      simpa using hinv.const_mul (B * s⁻¹ * I)
    have hh' : Tendsto (fun M : ℕ => ((B * s⁻¹ * I) * ((M:ℝ)⁻¹))^2) atTop (𝓝 0) := by
      simpa using hh.pow 2
    convert hh' using 1
    funext M
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hhalf : Tendsto (fun M : ℕ => M/2) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (2*n)] with M hM
    omega
  have ht : Tendsto (fun M : ℕ => (1/2:ℝ)^(M/2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hhalf
  simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.mul (hr.add ht)) :
    Tendsto (fun M : ℕ => E * (C * (((B / ((M:ℝ)*s))*I)^2 + (1/2:ℝ)^(M/2)))) atTop (𝓝 (E*(C*(0+0)))))

/-- A dimension can be fixed before the asymptotic variable so that the
coefficient is below any prescribed positive threshold. -/
theorem exists_cancellation_dimension (E C B s I η : ℝ) (hη : 0 < η) :
    ∃ M : ℕ, 0 < M ∧ E * (C * (((B / ((M:ℝ)*s))*I)^2 + (1/2:ℝ)^(M/2))) < η := by
  have hh := (cancellation_coefficient_tendsto_zero E C B s I).eventually (eventually_lt_nhds hη)
  obtain ⟨M, hM, hpos⟩ := (hh.and (eventually_ge_atTop 1)).exists
  exact ⟨M, by omega, hM⟩

#print axioms cancellation_coefficient_tendsto_zero
#print axioms exists_cancellation_dimension
end PrimeShifts
