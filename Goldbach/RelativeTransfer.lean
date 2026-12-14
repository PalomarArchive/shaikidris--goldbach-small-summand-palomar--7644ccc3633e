module
public import Goldbach.ActualDivisorCounting
public import PrimorialRatioBound
@[expose] public section
namespace GoldbachEvenClasses
open Filter PrimeShifts
open scoped Topology

/-- The primorial main-term scale dominates a fixed inverse power. -/
theorem goldbach_primorial_scale_lower {m : ℕ} (h : Fin m → ℤ)
    (K : ℕ) (L : ℝ) (hL : 1 ≤ L) :
    1 / L^(m+2) ≤
      ‖(L:ℂ)^(-((shiftValues h).card:ℤ)) *
        (((primorial K : ℂ) / (Nat.totient (primorial K) : ℂ)) ^ (shiftValues h).card)‖ := by
  have hb := inverse_power_tail_le_primorial_scale h K L hL
  have hs : 1 ≤ Real.sqrt L := by
    have hsq := Real.sq_sqrt (by linarith : 0 ≤ L)
    have hn := Real.sqrt_nonneg L
    nlinarith
  have hn : 0 ≤ ‖(L:ℂ)^(-((shiftValues h).card:ℤ)) *
      (((primorial K : ℂ) / (Nat.totient (primorial K) : ℂ)) ^ (shiftValues h).card)‖ := norm_nonneg _
  exact hb.trans (div_le_self hn hs)

/-- A superpolynomially small counting error transfers a relative asymptotic
from a density sum to the actual average, provided the main-term scale is not
smaller than a fixed inverse power. -/
theorem relative_asymptotic_of_power_counting_error
    (a d r s : ℝ → ℝ) (k : ℕ)
    (hc : Tendsto (fun L => |a L - d L| * L^k) atTop (𝓝 0))
    (hs : ∀ᶠ L : ℝ in atTop, 0 ≤ s L ∧ 1 / L^k ≤ s L)
    (hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop, |d L-r L| ≤ s L*ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop, |a L-r L| ≤ s L*ε := by
  intro ε hε
  have hc' : ∀ᶠ L : ℝ in atTop, |a L-d L| * L^k < ε/2 :=
    hc.eventually (eventually_lt_nhds (by linarith : (0:ℝ) < ε/2))
  filter_upwards [hc', hs, hd (ε/2) (by linarith), eventually_ge_atTop (1:ℝ)] with L hcL hsL hdL hL
  have hp : 0 < L^k := pow_pos (by linarith) _
  have ha : |a L-d L| ≤ s L*(ε/2) := by
    have hdiv : |a L-d L| < (ε/2) / L^k := (lt_div_iff₀ hp).2 hcL
    have hm := mul_le_mul_of_nonneg_left hsL.2 (show 0 ≤ ε/2 by positivity)
    have heq : (ε/2) / L^k = (ε/2) * (1/L^k) := by ring
    rw [heq] at hdiv
    nlinarith
  have htriangle : |a L-r L| ≤ |a L-d L| + |d L-r L| := by
    have hh := abs_add_le (a L-d L) (d L-r L)
    convert hh using 1 <;> ring
  nlinarith

#print axioms goldbach_primorial_scale_lower
#print axioms relative_asymptotic_of_power_counting_error
end GoldbachEvenClasses
