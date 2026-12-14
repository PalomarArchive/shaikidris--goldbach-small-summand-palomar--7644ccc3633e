module
public import Goldbach.UniformPaddedMoment
public import Goldbach.ManuscriptPaddingRadius
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter PrimeShifts
open scoped Topology

/-- The integer radius floor(L^4) meets the geometric requirements used by
the uniform padded moment theorem. -/
theorem fourth_floor_radius_admissible :
    ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ (⌊L^4⌋₊:ℤ) ∧
      ((⌊L^4⌋₊:ℤ):ℝ) ≤ Real.exp L ∧ ((⌊L^4⌋₊:ℤ):ℝ) ≤ L^4 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (Real.tendsto_exp_div_pow_atTop 4).eventually_ge_atTop 1] with L hL he
  have hLpos : 0 < L := by linarith
  have hpow : 1 ≤ L^4 := by nlinarith [sq_nonneg (L^2-1)]
  have hfloor : (⌊L^4⌋₊:ℝ) ≤ L^4 := Nat.floor_le (by positivity)
  have hexp : L^4 ≤ Real.exp L := (one_le_div (pow_pos hLpos 4)).mp he
  have hone : 1 ≤ ⌊L^4⌋₊ := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using hpow
  exact ⟨hLpos,by exact_mod_cast hone,by exact_mod_cast hfloor.trans hexp,by exact_mod_cast hfloor⟩

/-- The manuscript's selected-class padding construction provides an
eligible class and set at every sufficiently large scale. -/
theorem natural_padded_eligible_exists (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∃ x, naturalPaddedEligible C L (⌊L^4⌋₊:ℤ) x := by
  filter_upwards [manuscript_selected_padding_eventual C hC,
    eventually_ge_atTop (1:ℝ)] with L hselect hL
  let W := primorial (smallRadiusCutoff L)
  letI : NeZero W := ⟨Nat.ne_of_gt (primorial_pos _)⟩
  have hW : (0:ℝ) < W := by exact_mod_cast primorial_pos (smallRadiusCutoff L)
  obtain ⟨A,hA,hclasses⟩ := hselect ∅ (by simp) (by simp; positivity)
  have hApos : 0 < A.card := by
    have hh : (0:ℝ) < (A.card:ℝ) := lt_of_lt_of_le (by positivity : (0:ℝ)<(W:ℝ)/4) hA
    exact_mod_cast hh
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hApos
  obtain ⟨S,_,hcard,hS⟩ := hclasses a ha
  refine ⟨(a.val,S),?_,?_,?_⟩
  · exact ZMod.val_lt a
  · intro s hs
    obtain ⟨hsbound,hsodd,hsunit⟩ := hS s hs
    have hspos : 0 < s := by omega
    have hfloor : s ≤ ⌊L^4⌋₊ := Nat.le_floor hsbound.le
    refine ⟨hspos,by exact_mod_cast hfloor,?_⟩
    simpa only [ZMod.natCast_zmod_val] using hsunit
  · exact hcard

#print axioms fourth_floor_radius_admissible
#print axioms natural_padded_eligible_exists
end GoldbachEvenClasses
