module
public import EulerLocalProductVariation
@[expose] public section

namespace PrimeShifts

/-- On the closed right half-plane, a prime-power coordinate varies from
its value at zero by at most 2 log(q) times the frequency norm. This bound
is global: large frequencies are handled using the unit-disk bound. -/
theorem primePower_frequency_bound (q : ℝ) (s : ℂ) (hq : 1 ≤ q)
    (hs : 0 ≤ s.re) :
    ‖(q : ℂ)^(-s) - 1‖ ≤ 2 * Real.log q * ‖s‖ := by
  have hq0 : 0 < q := by linarith
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hq0)
  have hlog : 0 ≤ Real.log q := Real.log_nonneg hq
  have hnormlog : ‖Complex.log (q : ℂ)‖ = Real.log q := by
    rw [← Complex.ofReal_log hq0.le, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog]
  let t : ℂ := Complex.log (q : ℂ) * (-s)
  have ht : ‖t‖ = Real.log q * ‖s‖ := by
    dsimp [t]
    rw [norm_mul, hnormlog, norm_neg]
  have hexp : (q : ℂ)^(-s) = Complex.exp t := Complex.cpow_def_of_ne_zero hqc (-s)
  by_cases hsmall : ‖t‖ ≤ 1
  · rw [hexp]
    exact (Complex.norm_exp_sub_one_le hsmall).trans_eq (by rw [ht]; ring)
  · have hunit : ‖(q : ℂ)^(-s)‖ ≤ 1 := primePower_norm_le_one q s hq hs
    have htri := norm_sub_le ((q : ℂ)^(-s)) (1 : ℂ)
    simp only [norm_one] at htri
    have hlarge : 1 < ‖t‖ := lt_of_not_ge hsmall
    rw [ht] at hlarge
    nlinarith

#print axioms primePower_frequency_bound
end PrimeShifts
