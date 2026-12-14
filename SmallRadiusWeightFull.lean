module
public import SmallRadiusWeightProduct
public import PrimeShifts.MomentOrder
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The truncated shift weight is bounded by the paper's full singular
factor for every nonzero signed shift. -/
theorem truncated_shift_weight_le_singular (K : ℕ) (a : ℤ) (ha : a ≠ 0) :
    truncatedShiftWeight K a ≤ singularFactor a.natAbs := by
  classical
  let S : Finset ℕ := ((primeCutoff K).erase 2).filter (fun p : ℕ => a % (p:ℤ) = 0)
  let T := a.natAbs.primeFactors.filter (2 < ·)
  let g : ℕ → ℝ := fun p => ((p:ℝ)-1)/((p:ℝ)-2)
  have heq : truncatedShiftWeight K a = ∏ p ∈ S, g p := by
    unfold truncatedShiftWeight
    dsimp [S,g]
    rw [Finset.prod_filter]
  have hsub : S ⊆ T := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hp'' := Finset.mem_erase.mp hp'.1
    have hprime : p.Prime := (Finset.mem_filter.mp hp''.2).2
    have hgt : 2 < p := by have hh := hprime.two_le; omega
    have hdvd : p ∣ a.natAbs := Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero hp'.2)
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime,hdvd,Int.natAbs_ne_zero.mpr ha⟩, hgt⟩
  have hg (p : ℕ) (hp : p ∈ T) : 1 ≤ g p := by
    have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
    have hpR : (2:ℝ) < p := by exact_mod_cast hp2
    dsimp [g]
    apply (le_div_iff₀ (by linarith : (0:ℝ) < p-2)).2
    linarith
  rw [heq]
  change (∏ p ∈ S, g p) ≤ ∏ p ∈ T, g p
  apply Finset.prod_le_prod_of_subset_of_one_le₀ hsub
  · intro p hp
    exact (hg p (hsub hp)).trans' (by norm_num)
  · intro p hp hnot
    exact hg p hp

/-- The per-shift reduced-class factor is bounded by twice the full paper
weight. -/
theorem one_shift_class_full_weight_bound (K : ℕ) (a : ℤ) (hK : 2 ≤ K) (ha : a ≠ 0) :
    ((primorial K:ℝ)/(Nat.totient (primorial K):ℝ)) *
      (((reducedShiftClasses (primorial K)).filter
        (fun b => shiftGoodInClass (primorial K) b a)).card:ℝ) /
          (Nat.totient (primorial K):ℝ) ≤ 2*singularFactor a.natAbs :=
  (one_shift_class_weight_bound K a hK).trans
    (mul_le_mul_of_nonneg_left (truncated_shift_weight_le_singular K a ha) (by norm_num))

/-- The paper's existing optimized Hölder estimate also controls the
truncated weights, uniformly in the cutoff. -/
theorem truncated_shift_weight_sum_holder :
    ∃ A : ℝ, 0 < A ∧ ∀ (K R : ℕ) (H : Finset ℤ), H.Nonempty →
      (∀ h ∈ H, h ≠ 0 ∧ h.natAbs ≤ R) →
      (∑ h ∈ H, truncatedShiftWeight K h) ≤
        (H.card:ℝ)*A*Real.log (Real.log ((2*(R:ℝ))/H.card)+4) := by
  obtain ⟨C,hC⟩ := prime_reciprocal_input_of_mertens_bound Mertens.sum_prime_div_eq_log_log
  refine ⟨Real.exp 1 * Real.exp (C+14),by positivity,?_⟩
  intro K R H hne hH
  have hbound := signed_holder_optimized C hC H R hne hH (signed_ratio_ge_one H R hne hH)
  have hsum : (∑ h ∈ H, truncatedShiftWeight K h) ≤ ∑ h ∈ H, singularFactor h.natAbs := by
    apply Finset.sum_le_sum
    intro h hh
    exact truncated_shift_weight_le_singular K h (hH h hh).1
  calc
    _ ≤ ∑ h ∈ H, singularFactor h.natAbs := hsum
    _ ≤ (H.card:ℝ) * Real.exp 1 * Real.exp (C+14) *
      Real.log (Real.log ((2*(R:ℝ))/H.card)+4) := hbound
    _ = _ := by ring

/-- The half-class conclusion follows from the explicit optimized
Hölder budget on the original nonzero shift list. -/
theorem selected_half_of_holder_budget :
    ∃ A : ℝ, 0 < A ∧ ∀ (L C₀ : ℝ) (H : Finset ℤ) (R : ℕ),
      0 < L → 0 < C₀ → 2 ≤ smallRadiusCutoff L → H.Nonempty →
      (∀ h ∈ H, h ≠ 0 ∧ h.natAbs ≤ R) →
      (H.card:ℝ)*A*Real.log (Real.log ((2*(R:ℝ))/H.card)+4) ≤ C₀*L/4 →
      ((reducedShiftClasses (primorial (smallRadiusCutoff L))).card:ℝ) ≤
        2*((selectedShiftClasses H L C₀).card:ℝ) := by
  obtain ⟨A,hA,hbound⟩ := truncated_shift_weight_sum_holder
  refine ⟨A,hA,?_⟩
  intro L C₀ H R hL hC hK hne hH hbudget
  apply selected_half_of_truncated_weight_sum H L C₀ hL hC hK
  exact (hbound (smallRadiusCutoff L) R H hne hH).trans hbudget

#print axioms selected_half_of_holder_budget
#print axioms truncated_shift_weight_sum_holder
#print axioms truncated_shift_weight_le_singular
#print axioms one_shift_class_full_weight_bound
end PrimeShifts
