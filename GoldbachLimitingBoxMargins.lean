module
public import Mathlib.Tactic
@[expose] public section
namespace GoldbachLimit

/-- Below the transition point, the limiting margin factors into two
nonpositive factors; moving the height below 63/100 makes it strict. -/
theorem low_box_margin (s u : ℝ)
    (hslo : (69:ℝ)/100 ≤ s) (hshi : s ≤ 7/10) (hu : u < 63/100) :
    0 < 9-10*s ∧ 0 < 5-2*s ∧
      0 < (2*(1-s)-1/4)*(5-2*s)-u*(9-10*s) := by
  have hA : 0 < 9-10*s := by linarith
  have hB : 0 < 5-2*s := by linarith
  have hp : 0 ≤ (s-7/10)*(s-11/10) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have hg : 0 < (63/100-u)*(9-10*s) := mul_pos (by linarith) hA
  have hid : (2*(1-s)-1/4)*(5-2*s)-(63/100)*(9-10*s) =
      4*(s-7/10)*(s-11/10) := by ring
  exact ⟨hA,hB,by nlinarith⟩

/-- The first high-side branch has strict margin below height 63/100. -/
theorem high_box_margin_one (s u : ℝ)
    (hslo : (7:ℝ)/10 ≤ s) (hshi : s ≤ 71/100) (hu : u < 63/100) :
    0 < 52/5-12*s ∧ 0 < 4/5+4*s ∧
      0 < (2*(1-s)-1/4)*(4/5+4*s)-u*(52/5-12*s) := by
  have hA : 0 < 52/5-12*s := by linarith
  have hB : 0 < 4/5+4*s := by linarith
  have hp : 0 ≤ (s-7/10)*(23/25-s) := mul_nonneg (by linarith) (by linarith)
  have hg : 0 < (63/100-u)*(52/5-12*s) := mul_pos (by linarith) hA
  have hid : (2*(1-s)-1/4)*(4/5+4*s)-(63/100)*(52/5-12*s) =
      8*(s-7/10)*(23/25-s) := by ring
  exact ⟨hA,hB,by nlinarith⟩

/-- The second high-side branch has strict margin below height 63/100. -/
theorem high_box_margin_two (s u : ℝ)
    (hslo : (7:ℝ)/10 ≤ s) (hshi : s ≤ 71/100) (hu : u < 63/100) :
    0 < 66/5-16*s ∧ 0 < 39/5-6*s ∧
      0 < (2*(1-s)-1/4)*(39/5-6*s)-u*(66/5-16*s) := by
  have hA : 0 < 66/5-16*s := by linarith
  have hB : 0 < 39/5-6*s := by linarith
  have hp : 0 ≤ (s-7/10)*(s-127/200) := mul_nonneg (by linarith) (by linarith)
  have hg : 0 < (63/100-u)*(66/5-16*s) := mul_pos (by linarith) hA
  have hid : (2*(1-s)-1/4)*(39/5-6*s)-(63/100)*(66/5-16*s) =
      12*(s-7/10)*(s-127/200) := by ring
  exact ⟨hA,hB,by nlinarith⟩

/-- At the claimed limiting point the three margin polynomials vanish. -/
theorem transition_box_equalities :
    (2*(1-(7:ℝ)/10)-1/4)*(5-2*(7/10))-(63/100)*(9-10*(7/10)) = 0 ∧
    (2*(1-(7:ℝ)/10)-1/4)*(4/5+4*(7/10))-(63/100)*(52/5-12*(7/10)) = 0 ∧
    (2*(1-(7:ℝ)/10)-1/4)*(39/5-6*(7/10))-(63/100)*(66/5-16*(7/10)) = 0 := by
  norm_num

#print axioms low_box_margin
#print axioms high_box_margin_one
#print axioms high_box_margin_two
#print axioms transition_box_equalities
end GoldbachLimit
