module
public import FermatGaussianFrequency
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

@[expose] public section

/-! # A common primitive on the logarithmic coordinate for all endpoints -/

namespace PrimeShifts
open Finset Real FermatRank

variable {ι : Type} (s : Finset ι) (z : ι → ℂ)

/-- The indexing set may list the same ordinate with its full multiplicity. -/
noncomputable def windowZeroSum (n : ℕ) : ℂ :=
  ∑ i ∈ s, (n:ℂ)^(z i) / z i

noncomputable def windowZeroEnergy : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, if |(z i).im-(z j).im| ≤ 1 then (1:ℝ) else 0

theorem window_zero_log_integral (hz : ∀ i ∈ s, (z i).re = 1/2)
    {X : ℝ} (hX : 0 < X) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (∫ v in log ((m:ℝ)/X)..log ((n:ℝ)/X),
      fermatExponentialSum s z (fun i => (X:ℂ)^(z i)) v) =
      windowZeroSum s z n - windowZeroSum s z m := by
  let a := fun i => (X:ℂ)^(z i)
  let F := fun v : ℝ => ∑ i ∈ s, a i * Complex.exp (z i * v) / z i
  have hd (v : ℝ) : HasDerivAt F (fermatExponentialSum s z a v) v := by
    unfold F fermatExponentialSum
    refine HasDerivAt.fun_sum (fun i hi => ?_)
    have hi0 : z i ≠ 0 := by
      intro he
      have := hz i hi
      rw [he,Complex.zero_re] at this
      norm_num at this
    have h := ((((hasDerivAt_id' v).ofReal_comp.const_mul (z i)).cexp.const_mul (a i)).div_const (z i))
    rw [Complex.ofReal_one,mul_one,← mul_assoc,mul_div_cancel_right₀ _ hi0] at h
    exact h
  have he (k : ℕ) (hk : 0 < k) : F (log ((k:ℝ)/X)) = windowZeroSum s z k := by
    have hk' : 0 < (k:ℝ)/X := by positivity
    refine sum_congr rfl fun i _ => ?_
    have hp : (((k:ℝ)/X:ℝ):ℂ)^(z i) = Complex.exp (z i * (log ((k:ℝ)/X):ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hk'.ne'),
        ← Complex.ofReal_log hk'.le,mul_comm]
    dsimp only [a]
    rw [← hp,← Complex.mul_cpow_ofReal_nonneg hX.le hk'.le,← Complex.ofReal_mul,
      mul_div_cancel₀ _ hX.ne',Complex.ofReal_natCast]
  have hc : Continuous (fermatExponentialSum s z a) := by
    unfold fermatExponentialSum
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
    (hc.intervalIntegrable _ _),he n hn,he m hm]

end PrimeShifts
