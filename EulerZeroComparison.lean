module
public import EulerFullConvergence
@[expose] public section

namespace PrimeShifts
open Finset

/-- Nonempty subsets have exactly one more odd than nonempty even subsets. -/
theorem nonempty_powerset_odd_even_card {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (hS : S.Nonempty) :
    ((S.powerset.erase ∅).filter (fun U => Even U.card)).card + 1 =
      ((S.powerset.erase ∅).filter (fun U => ¬Even U.card)).card := by
  classical
  have hprod := nonemptySubsetSigns_product S (fun _ => (1 : ℂ))
  have hz : (∏ i ∈ S, (1 - (1 : ℂ))) = 0 := by
    obtain ⟨i, hi⟩ := hS
    exact Finset.prod_eq_zero hi (by simp)
  have hsign := nonemptySubsetSigns_parity S (fun _ => (1 : ℂ))
  simp only [Finset.prod_const_one, mul_one] at hprod hsign
  rw [hz] at hprod
  have hc :
      ((((S.powerset.erase ∅).filter (fun U => Even U.card)).card : ℕ) : ℂ) -
      ((((S.powerset.erase ∅).filter (fun U => ¬Even U.card)).card : ℕ) : ℂ) = -1 := by
    simpa only [Finset.sum_const_zero, Finset.sum_const, nsmul_eq_mul, mul_one, zero_sub] using hsign.symm.trans hprod
  have hr := congrArg Complex.re hc
  simp only [Complex.sub_re, Complex.natCast_re, Complex.neg_re, Complex.one_re] at hr
  have hr' : ((((S.powerset.erase ∅).filter (fun U => Even U.card)).card : ℕ) : ℝ) + 1 =
      ((((S.powerset.erase ∅).filter (fun U => ¬Even U.card)).card : ℕ) : ℝ) := by linarith
  exact_mod_cast hr'

/-- A nonempty block contributes exactly one factor 1 - 1/q at zero. -/
theorem localComparison_block_zero {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (hS : S.Nonempty) (q : ℝ) (hq : 2 ≤ q) :
    localComparison ((S.powerset.erase ∅).filter (fun U => ¬Even U.card))
      ((S.powerset.erase ∅).filter (fun U => Even U.card)) (fun _ => 1) q =
      1 - 1 / (q : ℂ) := by
  classical
  have hc := nonempty_powerset_odd_even_card S hS
  have hqpos : 0 < q := by linarith
  have hreal : (0 : ℝ) < 1 - 1 / q := by
    have hx : 1 / q ≤ (1 / 2 : ℝ) := by
      apply (div_le_iff₀ hqpos).2
      linarith
    linarith
  have ha : (1 : ℂ) - 1 / (q : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hreal)
  simp only [localComparison, Finset.prod_const]
  rw [← hc, pow_succ]
  field_simp

/-- At zero frequencies the paper's comparison factor is one copy of
1 - 1/p per distinct integer shift. -/
theorem paperComparisonFactor_zero (m : ℕ) (h : Fin m → ℤ) (p : ℕ)
    (hp : 2 ≤ (p : ℝ)) :
    paperComparisonFactor m h p (fun _ => 0) =
      (1 - 1 / ((p : ℝ) : ℂ)) ^ (shiftValues h).card := by
  classical
  have hp0 : 0 < (p : ℝ) := by linarith
  unfold paperComparisonFactor
  rw [← localComparison_as_paper_product h (fun _ => 0) (p : ℝ) hp0]
  simp only [neg_zero, Complex.cpow_zero, Finset.prod_const_one]
  rw [localComparison_shiftBlocks]
  calc
    _ = ∏ _a ∈ shiftValues h, (1 - 1 / ((p : ℝ) : ℂ)) := by
      apply Finset.prod_congr rfl
      intro a ha
      obtain ⟨i, hi, hia⟩ := Finset.mem_image.mp ha
      have hblock : (coordinateShiftBlock h a).Nonempty := by
        refine ⟨i, ?_⟩
        simp only [coordinateShiftBlock, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hia
      exact localComparison_block_zero (coordinateShiftBlock h a) hblock (p : ℝ) hp
    _ = _ := by simp

#print axioms paperComparisonFactor_zero
#print axioms localComparison_block_zero
#print axioms nonempty_powerset_odd_even_card
end PrimeShifts
