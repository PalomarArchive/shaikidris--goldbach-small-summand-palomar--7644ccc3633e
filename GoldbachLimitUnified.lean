module
public import GoldbachLimitPowerUniform
@[expose] public section
namespace GoldbachLimit
open Goldbach

/-- Both length regimes share one height. The hypotheses are the respective
analytic upper bounds on the global and local count exponents; the large-length
finite envelope and the small-length finite-power choice supply strict margin. -/
theorem headline_all_lengths_margin (η z : ℝ)
    (hη : (37:ℝ)/100 < η) (hz : 0 < z) :
    ∃ u : ℝ, 1-η < u ∧ u < 63/100 ∧ u+u/2 < 1 ∧ u+1/4+1/25 < 1 ∧
      ∀ s ν n m : ℝ, (1:ℝ)/2 ≤ s → s < 1 → z ≤ ν → ν ≤ 63/200 →
      ((1:ℝ)/50 ≤ ν →
        n ≤ min (zeroDensityCount u s ν) (zeroDensityGlobal u s)) →
      ((1:ℝ)/50 ≤ ν →
        m ≤ min (min (zeroDensityCount u s ν) (zeroDensityGlobal u s))
          (zeroDensityCount (1/4) s ν)) →
      (ν < (1:ℝ)/50 → ∀ k : ℕ, 1 ≤ k → k ≤ ⌈u/z⌉₊ → u ≤ (k:ℝ)*ν →
        n ≤ max (2*(1-s)*(k:ℝ)*ν) (u+(1-2*s)*(k:ℝ)*ν)) →
      (ν < (1:ℝ)/50 → ∀ k : ℕ, 1 ≤ k → k ≤ ⌈((1:ℝ)/4)/z⌉₊ →
        (1:ℝ)/4 ≤ (k:ℝ)*ν →
        m ≤ max (2*(1-s)*(k:ℝ)*ν) ((1:ℝ)/4+(1-2*s)*(k:ℝ)*ν)) →
      n+m < 2*(1-s) := by
  obtain ⟨u,hu0,hu1,huη,_,huv,hshort⟩ := limiting_height_exists η hη
  refine ⟨u,huη,hu1,huv,hshort,?_⟩
  intro s ν n m hs0 hs1 hνz hνmax hng hmg hns hms
  by_cases hv : (1:ℝ)/50 ≤ ν
  · have hmargin := limiting_cutoff_full_strict_margin s ν u hs0 hs1 hv hνmax hu0 hu1
    have hn := hng hv
    have hm := hmg hv
    have hmargin' : 0 < 2*(1-s) - min (zeroDensityCount u s ν) (zeroDensityGlobal u s) -
        min (min (zeroDensityCount u s ν) (zeroDensityGlobal u s)) (zeroDensityCount (1/4) s ν) := by
      simpa only [zeroDensityMargin, show (1:ℝ)-3/4 = 1/4 by norm_num] using hmargin
    linarith
  · have hν : ν < (1:ℝ)/50 := by linarith
    exact small_nu_margin_finite_powers s u (1/4) z ν n m hs1 (by linarith)
      (by norm_num) hz hνz (by linarith) (hns hν) (hms hν)

#print axioms headline_all_lengths_margin
end GoldbachLimit
