module
public import Goldbach.PaddingDensityLimit
public import Mathlib.Analysis.SpecialFunctions.Choose
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter PrimeShifts Asymptotics
open scoped Topology

/-- A positive target density and a vanishing positive scale force the
ceiling-padded cardinality to diverge. -/
theorem ceil_padding_tendsto_atTop (alpha : ℝ) (ha : 0 < alpha)
    (d : ℝ → ℝ) (hpos : ∀ᶠ L : ℝ in atTop, 0 < d L)
    (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun L : ℝ => ⌈alpha / d L⌉₊) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  have hsmall : ∀ᶠ L : ℝ in atTop, d L < alpha / ((n:ℝ)+1) :=
    hd.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hpos,hsmall] with L hL hs
  have hnd : (n:ℝ) ≤ alpha / d L := by
    apply (le_div_iff₀ hL).2
    have hh := (lt_div_iff₀ (show (0:ℝ)<(n:ℝ)+1 by positivity)).mp hs
    nlinarith
  exact_mod_cast hnd.trans (Nat.le_ceil (alpha / d L))

/-- Fixed-dimensional binomial coefficients of the padded set have the
Poisson-scale limit. -/
theorem ceil_padding_binomial_tendsto (alpha : ℝ) (ha : 0 < alpha)
    (d : ℝ → ℝ) (hpos : ∀ᶠ L : ℝ in atTop, 0 < d L)
    (hd : Tendsto d atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun L : ℝ => ((⌈alpha/d L⌉₊.choose j : ℕ):ℝ) * (d L)^j)
      atTop (𝓝 (alpha^j / j.factorial)) := by
  let m : ℝ → ℕ := fun L => ⌈alpha/d L⌉₊
  have hm : Tendsto m atTop atTop := ceil_padding_tendsto_atTop alpha ha d hpos hd
  have hmd : Tendsto (fun L : ℝ => (m L:ℝ)*d L) atTop (𝓝 alpha) :=
    ceil_padding_density_tendsto alpha ha.le d hpos hd
  have hc : (fun L : ℝ => ((m L).choose j:ℝ)) ~[atTop]
      (fun L : ℝ => (m L:ℝ)^j / j.factorial) := by
    simpa only [Function.comp_def] using (isEquivalent_choose j).comp_tendsto hm
  have heq : (fun L : ℝ => ((m L).choose j:ℝ) * d L^j) ~[atTop]
      (fun L : ℝ => ((m L:ℝ)*d L)^j / j.factorial) := by
    calc
      _ ~[atTop] (fun L : ℝ => ((m L:ℝ)^j / j.factorial) * d L^j) :=
        hc.mul IsEquivalent.refl
      _ ~[atTop] _ := EventuallyEq.isEquivalent (.of_eq (by funext L; rw [mul_pow]; ring))
  apply (IsEquivalent.tendsto_nhds_iff heq).mpr
  simpa [div_eq_mul_inv] using (hmd.pow j).mul_const ((j.factorial:ℝ)⁻¹)

#print axioms ceil_padding_tendsto_atTop
#print axioms ceil_padding_binomial_tendsto
end GoldbachEvenClasses
