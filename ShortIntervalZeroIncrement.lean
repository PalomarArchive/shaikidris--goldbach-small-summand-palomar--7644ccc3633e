module
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic

@[expose] public section

namespace PrimeShifts

/-- A zero contribution changes across a positive interval by at most the
interval length times the left endpoint to the power `Re ρ - 1`. This is the
short-interval cancellation that is lost when bounding the endpoints separately. -/
theorem norm_cpow_div_sub_le_interval {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (ρ : ℂ) (hρ : ρ ≠ 0) (hre : ρ.re ≤ 1) :
    ‖(b : ℂ)^ρ / ρ - (a : ℂ)^ρ / ρ‖ ≤ a^(ρ.re - 1) * (b-a) := by
  let f : ℝ → ℂ := fun t => (t : ℂ)^ρ / ρ
  let f' : ℝ → ℂ := fun t => (t : ℂ)^(ρ-1)
  have hd : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f (f' t) (Set.Icc a b) t := by
    intro t ht
    have htpos : 0 < t := ha.trans_le ht.1
    have hder := (hasDerivAt_ofReal_cpow_const (ne_of_gt htpos) hρ).div_const ρ
    have hder' : HasDerivAt f (f' t) t := by
      convert hder using 1
      dsimp [f']
      field_simp
    exact hder'.hasDerivWithinAt
  have hb : ∀ t ∈ Set.Ico a b, ‖f' t‖ ≤ a^(ρ.re - 1) := by
    intro t ht
    have htpos : 0 < t := ha.trans_le ht.1
    dsimp [f']
    rw [Complex.norm_cpow_eq_rpow_re_of_pos htpos, Complex.sub_re, Complex.one_re]
    exact Real.rpow_le_rpow_of_nonpos ha ht.1 (by linarith)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd hb b ⟨hab, le_rfl⟩
  exact h

#print axioms norm_cpow_div_sub_le_interval
end PrimeShifts
