module
public import GoldbachLimitingBoxMargins
@[expose] public section
namespace GoldbachLimit

/-- A strict cross-multiplied margin bounds the minimum of an increasing
and a nonincreasing affine branch, without needing a case-specific optimizer. -/
theorem min_affine_lt_of_margin (a b r d u g v : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hr : r ≤ 0) (hba : b = a-r)
    (hmargin : 0 < (g-d)*b-u*a) :
    min (d+a*v) (d+u+r*v) < g := by
  by_cases hv : b*v ≤ u
  · have hm := mul_le_mul_of_nonneg_left hv ha.le
    have hid : b*(d+a*v) = d*b+a*(b*v) := by ring
    have hscaled : b*(d+a*v) < b*g := by nlinarith
    exact (min_le_left _ _).trans_lt (lt_of_mul_lt_mul_left hscaled hb.le)
  · have hv' : 0 ≤ b*v-u := by linarith
    have hm : r*(b*v-u) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hr hv'
    have hid : b*(d+u+r*v) = d*b+a*u+r*(b*v-u) := by rw [hba]; ring
    have hscaled : b*(d+u+r*v) < b*g := by nlinarith
    exact (min_le_right _ _).trans_lt (lt_of_mul_lt_mul_left hscaled hb.le)

/-- In the lower half of the transition box, the local mean-value term
plus the smaller global power-three/power-four alternative has strict margin. -/
theorem low_box_mean_value_branches (s u v : ℝ)
    (hslo : (69:ℝ)/100 ≤ s) (hshi : s ≤ 7/10) (hu : u < 63/100) :
    min (1/4+(1-2*s)*v+8*(1-s)*v)
      (1/4+(1-2*s)*v+u+3*(1-2*s)*v) < 2*(1-s) := by
  obtain ⟨ha,hb,hm⟩ := low_box_margin s u hslo hshi hu
  have hr : 4-8*s ≤ 0 := by linarith
  have heq : 5-2*s = (9-10*s)-(4-8*s) := by ring
  have hh := min_affine_lt_of_margin (9-10*s) (5-2*s) (4-8*s) (1/4) u (2*(1-s)) v ha hb hr heq hm
  have h1 : 1/4+(1-2*s)*v+8*(1-s)*v = 1/4+(9-10*s)*v := by ring
  have h2 : 1/4+(1-2*s)*v+u+3*(1-2*s)*v = 1/4+u+(4-8*s)*v := by ring
  rw [h1,h2]
  exact hh

/-- On the high side, the local Guth--Maynard term plus the first
power-three alternative has strict margin. -/
theorem high_box_first_branches (s u v : ℝ)
    (hslo : (7:ℝ)/10 ≤ s) (hshi : s ≤ 71/100) (hu : u < 63/100) :
    min (1/4+(12/5-4*s)*v+3*(18/5-4*s)*v)
      (1/4+(12/5-4*s)*v+u+3*(1-2*s)*v) < 2*(1-s) := by
  obtain ⟨ha,hb,hm⟩ := high_box_margin_two s u hslo hshi hu
  have hr : 27/5-10*s ≤ 0 := by linarith
  have heq : 39/5-6*s = (66/5-16*s)-(27/5-10*s) := by ring
  have hh := min_affine_lt_of_margin (66/5-16*s) (39/5-6*s) (27/5-10*s) (1/4) u (2*(1-s)) v ha hb hr heq hm
  have h1 : 1/4+(12/5-4*s)*v+3*(18/5-4*s)*v = 1/4+(66/5-16*s)*v := by ring
  have h2 : 1/4+(12/5-4*s)*v+u+3*(1-2*s)*v = 1/4+u+(27/5-10*s)*v := by ring
  rw [h1,h2]
  exact hh

/-- On the high side, the local Guth--Maynard term plus the second
power-three/power-four alternative also has strict margin. -/
theorem high_box_second_branches (s u v : ℝ)
    (hslo : (7:ℝ)/10 ≤ s) (hshi : s ≤ 71/100) (hu : u < 63/100) :
    min (1/4+(12/5-4*s)*v+8*(1-s)*v)
      (1/4+(12/5-4*s)*v+u+3*(12/5-4*s)*v) < 2*(1-s) := by
  obtain ⟨ha,hb,hm⟩ := high_box_margin_one s u hslo hshi hu
  have hr : 48/5-16*s ≤ 0 := by linarith
  have heq : 4/5+4*s = (52/5-12*s)-(48/5-16*s) := by ring
  have hh := min_affine_lt_of_margin (52/5-12*s) (4/5+4*s) (48/5-16*s) (1/4) u (2*(1-s)) v ha hb hr heq hm
  have h1 : 1/4+(12/5-4*s)*v+8*(1-s)*v = 1/4+(52/5-12*s)*v := by ring
  have h2 : 1/4+(12/5-4*s)*v+u+3*(12/5-4*s)*v = 1/4+u+(48/5-16*s)*v := by ring
  rw [h1,h2]
  exact hh

/-- The larger of the two high-side alternatives is still strictly below
the target exponent. -/
theorem high_box_combined_branches (s u v : ℝ)
    (hslo : (7:ℝ)/10 ≤ s) (hshi : s ≤ 71/100) (hu : u < 63/100) :
    max (min (1/4+(12/5-4*s)*v+3*(18/5-4*s)*v)
      (1/4+(12/5-4*s)*v+u+3*(1-2*s)*v))
      (min (1/4+(12/5-4*s)*v+8*(1-s)*v)
      (1/4+(12/5-4*s)*v+u+3*(12/5-4*s)*v)) < 2*(1-s) :=
  max_lt (high_box_first_branches s u v hslo hshi hu)
    (high_box_second_branches s u v hslo hshi hu)

/-- A common pair of upper bounds may be distributed across a maximum of
two source branches. -/
theorem min_pair_max_le_max_min (a b c d : ℝ) :
    min (min a b) (max c d) ≤ max (min c b) (min a d) := by
  by_cases h : c ≤ d
  · rw [max_eq_right h]
    apply le_trans ?_ (le_max_right _ _)
    apply le_min
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact min_le_right _ _
  · have hd : d ≤ c := le_of_not_ge h
    rw [max_eq_left hd]
    apply le_trans ?_ (le_max_left _ _)
    apply le_min
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (min_le_right _ _)

/-- The actual high-side minimum of the two mean-value bounds and the
Guth--Maynard maximum has the claimed strict exponent margin. -/
theorem high_box_source_minimum (s u v : ℝ)
    (hslo : (7:ℝ)/10 ≤ s) (hshi : s ≤ 71/100) (hu : u < 63/100) :
    min (min (1/4+(12/5-4*s)*v+8*(1-s)*v)
             (1/4+(12/5-4*s)*v+u+3*(1-2*s)*v))
        (max (1/4+(12/5-4*s)*v+3*(18/5-4*s)*v)
             (1/4+(12/5-4*s)*v+u+3*(12/5-4*s)*v)) < 2*(1-s) := by
  exact (min_pair_max_le_max_min _ _ _ _).trans_lt
    (high_box_combined_branches s u v hslo hshi hu)

#print axioms high_box_source_minimum
#print axioms high_box_combined_branches
#print axioms min_affine_lt_of_margin
#print axioms low_box_mean_value_branches
end GoldbachLimit
