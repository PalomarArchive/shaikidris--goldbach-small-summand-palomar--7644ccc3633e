module
public import SmallRadiusWeightFull
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- For a nonempty signed list of radius at most L², the logarithm in the
optimized Hölder estimate is at most 2 log log L for log L ≥ 5. -/
theorem small_radius_holder_log_bound (L : ℝ) (R : ℕ) (H : Finset ℤ)
    (hL : 0 < L) (hlogL : 5 ≤ Real.log L) (hne : H.Nonempty)
    (hH : ∀ h ∈ H, h ≠ 0 ∧ h.natAbs ≤ R) (hR : (R:ℝ) ≤ L^2) :
    Real.log (Real.log ((2*(R:ℝ))/H.card)+4) ≤ 2*Real.log (Real.log L) := by
  have hcard : (1:ℝ) ≤ H.card := by exact_mod_cast Finset.card_pos.mpr hne
  have hratio : (1:ℝ) ≤ (2*(R:ℝ))/H.card := signed_ratio_ge_one H R hne hH
  have hratio0 : 0 < (2*(R:ℝ))/H.card := by linarith
  have hbound : (2*(R:ℝ))/H.card ≤ 2*L^2 := by
    calc (2*(R:ℝ))/H.card ≤ 2*(R:ℝ) := div_le_self (by positivity) hcard
      _ ≤ 2*L^2 := by nlinarith
  have hlog := Real.log_le_log hratio0 hbound
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (ne_of_gt (pow_pos hL 2)), Real.log_pow] at hlog
  have hlog2 : Real.log (2:ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    linarith
  have hratioLog : 0 ≤ Real.log ((2*(R:ℝ))/H.card) := Real.log_nonneg hratio
  have hinner : 0 < Real.log ((2*(R:ℝ))/H.card)+4 := by linarith
  have hsq : Real.log ((2*(R:ℝ))/H.card)+4 ≤ (Real.log L)^2 := by nlinarith
  have hh := Real.log_le_log hinner hsq
  rw [Real.log_pow] at hh
  simpa only [Nat.cast_ofNat] using hh

/-- The manuscript-scale list budget bounds the truncated weight sum
linearly in L, uniformly in the cutoff. -/
theorem small_radius_shift_weight_budget :
    ∃ A : ℝ, 0 < A ∧ ∀ (L C : ℝ) (K R : ℕ) (H : Finset ℤ),
      0 < L → 5 ≤ Real.log L → 0 ≤ C → H.Nonempty →
      (∀ h ∈ H, h ≠ 0 ∧ h.natAbs ≤ R) → (R:ℝ) ≤ L^2 →
      (H.card:ℝ) ≤ C*L/(Real.log (Real.log L)) →
      (∑ h ∈ H, truncatedShiftWeight K h) ≤ A*C*L := by
  obtain ⟨A,hA,hholder⟩ := truncated_shift_weight_sum_holder
  refine ⟨2*A,by positivity,?_⟩
  intro L C K R H hL hlogL hC hne hH hR hcard
  have ht : 0 < Real.log (Real.log L) := Real.log_pos (by linarith)
  have hlog := small_radius_holder_log_bound L R H hL hlogL hne hH hR
  have hholder' := hholder K R H hne hH
  have hcard' : (H.card:ℝ)*Real.log (Real.log L) ≤ C*L := (le_div_iff₀ ht).mp hcard
  have hh : (H.card:ℝ)*A*Real.log (Real.log ((2*(R:ℝ))/H.card)+4) ≤
      (H.card:ℝ)*A*(2*Real.log (Real.log L)) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have hh' := mul_le_mul_of_nonneg_left hcard' (show 0 ≤ 2*A by positivity)
  calc
    _ ≤ (H.card:ℝ)*A*Real.log (Real.log ((2*(R:ℝ))/H.card)+4) := hholder'
    _ ≤ (H.card:ℝ)*A*(2*Real.log (Real.log L)) := hh
    _ = (2*A)*((H.card:ℝ)*Real.log (Real.log L)) := by ring
    _ ≤ (2*A)*(C*L) := hh'
    _ = _ := by ring

/-- The truncated shift-weight sum is O(R) for every signed nonzero
shift set of radius R, with no list-cardinality assumption. -/
theorem truncated_shift_weight_sum_linear_radius :
    ∃ A : ℝ, 0 < A ∧ ∀ (K R : ℕ) (H : Finset ℤ),
      (∀ h ∈ H, h ≠ 0 ∧ h.natAbs ≤ R) →
      (∑ h ∈ H, truncatedShiftWeight K h) ≤ A*(R:ℝ) := by
  obtain ⟨C,hC⟩ := prime_reciprocal_input_of_mertens_bound Mertens.sum_prime_div_eq_log_log
  let B : ℝ := (Real.exp (C+6)*Real.log 3)^2 * Real.exp 8
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨2*B,by positivity,?_⟩
  intro K R H hH
  have hpoint : ∀ h ∈ H, truncatedShiftWeight K h ≤ singularFactor h.natAbs ^ 2 := by
    intro h hh
    have ht := truncated_shift_weight_le_singular K h (hH h hh).1
    have hs := one_le_singularFactor h.natAbs
    nlinarith
  have hs := Finset.sum_le_sum hpoint
  have hsigned := signed_moment_bound H R 2 hH
  have hm := singular_moment_log_of_reciprocal C hC R 2 (by norm_num)
  have hm' : (∑ n ∈ Finset.Icc 1 R, singularFactor n ^ 2) ≤ (R:ℝ)*B := by
    norm_num only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.reduceAdd, OfNat.ofNat] at hm
    simpa [B] using hm
  calc
    _ ≤ ∑ h ∈ H, singularFactor h.natAbs ^ 2 := hs
    _ ≤ 2*(∑ n ∈ Finset.Icc 1 R, singularFactor n ^ 2) := hsigned
    _ ≤ 2*((R:ℝ)*B) := mul_le_mul_of_nonneg_left hm' (by norm_num)
    _ = _ := by ring

#print axioms truncated_shift_weight_sum_linear_radius
#print axioms small_radius_shift_weight_budget
#print axioms small_radius_holder_log_bound
end PrimeShifts
