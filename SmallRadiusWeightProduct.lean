module
public import SmallRadiusLocalWeight
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The positive shift weight truncated at the primorial cutoff. -/
noncomputable def truncatedShiftWeight (K : ℕ) (a : ℤ) : ℝ :=
  ∏ p ∈ (primeCutoff K).erase 2,
    if a % (p:ℤ) = 0 then ((p:ℝ)-1)/((p:ℝ)-2) else 1

/-- The primorial-to-totient ratio as a finite product of real local factors. -/
theorem primorial_ratio_real_product (K : ℕ) :
    (primorial K:ℝ)/(Nat.totient (primorial K):ℝ) =
      ∏ p ∈ primeCutoff K, (p:ℝ)/((p-1:ℕ):ℝ) := by
  classical
  have hp : ∀ p ∈ primeCutoff K, p.Prime := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  have hW : primorial K = ∏ p ∈ primeCutoff K, p := rfl
  rw [hW, totient_product_distinct_primes _ hp]
  simp only [Nat.cast_prod, Finset.prod_div_distrib]

/-- The normalized one-shift class probability is bounded by twice the
truncated shift weight, including zero local factors. -/
theorem one_shift_class_weight_bound (K : ℕ) (a : ℤ) (hK : 2 ≤ K) :
    ((primorial K:ℝ)/(Nat.totient (primorial K):ℝ)) *
      (((reducedShiftClasses (primorial K)).filter
        (fun b => shiftGoodInClass (primorial K) b a)).card:ℝ) /
          (Nat.totient (primorial K):ℝ) ≤ 2*truncatedShiftWeight K a := by
  classical
  let S := primeCutoff K
  let f : ℕ → ℝ := fun p => ((p:ℝ)/((p-1:ℕ):ℝ)) *
    (((p - ((if a % (p:ℤ) = 0 then 0 else 1) + 1):ℕ):ℝ)/((p-1:ℕ):ℝ))
  let g : ℕ → ℝ := fun p => if a % (p:ℤ) = 0 then ((p:ℝ)-1)/((p:ℝ)-2) else 1
  have hp2 : 2 ∈ S := by
    dsimp [S,primeCutoff]
    simp [Nat.prime_two, hK]
  have hfodd : ∀ p ∈ S.erase 2, 0 ≤ f p ∧ f p ≤ g p := by
    intro p hp
    obtain ⟨hne,hp⟩ := Finset.mem_erase.mp hp
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2
    have hgt : 2 < p := by have hh := hprime.two_le; omega
    have hreal : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    have hb := one_shift_local_weight_bound (p:ℝ) hreal (a % (p:ℤ) = 0)
    have hid := normalized_one_shift_factor_odd p a hprime hgt
    change 0 ≤ f p ∧ f p ≤ g p
    dsimp [f,g]
    rw [hid]
    exact hb
  have hf2 : 0 ≤ f 2 ∧ f 2 ≤ 2 := by
    dsimp [f]
    rw [normalized_one_shift_factor_two]
    split <;> norm_num
  have hprod : (∏ p ∈ S.erase 2, f p) ≤ ∏ p ∈ S.erase 2, g p := by
    apply Finset.prod_le_prod₀
    · intro p hp
      exact (hfodd p hp).1
    · intro p hp
      exact (hfodd p hp).2
  have hprod0 : 0 ≤ ∏ p ∈ S.erase 2, f p := Finset.prod_nonneg (fun p hp => (hfodd p hp).1)
  have hnorm : ((primorial K:ℝ)/(Nat.totient (primorial K):ℝ)) *
      (((reducedShiftClasses (primorial K)).filter
        (fun b => shiftGoodInClass (primorial K) b a)).card:ℝ) /
          (Nat.totient (primorial K):ℝ) = ∏ p ∈ S, f p := by
    rw [show ((primorial K:ℝ)/(Nat.totient (primorial K):ℝ)) *
      (((reducedShiftClasses (primorial K)).filter (fun b => shiftGoodInClass (primorial K) b a)).card:ℝ) /
        (Nat.totient (primorial K):ℝ) =
      ((primorial K:ℝ)/(Nat.totient (primorial K):ℝ)) *
      ((((reducedShiftClasses (primorial K)).filter (fun b => shiftGoodInClass (primorial K) b a)).card:ℝ) /
        (Nat.totient (primorial K):ℝ)) by ring]
    rw [primorial_ratio_real_product, single_shift_probability_explicit, ← Finset.prod_mul_distrib]
  rw [hnorm, ← Finset.mul_prod_erase S f hp2]
  change f 2 * (∏ p ∈ S.erase 2, f p) ≤ 2*(∏ p ∈ S.erase 2, g p)
  exact (mul_le_mul_of_nonneg_right hf2.2 hprod0).trans (mul_le_mul_of_nonneg_left hprod (by norm_num))

/-- A bound for the truncated shift-weight sum yields at least half of
the reduced classes, with the per-shift estimate discharged. -/
theorem selected_half_of_truncated_weight_sum (H : Finset ℤ) (L C₀ : ℝ)
    (hL : 0 < L) (hC : 0 < C₀) (hK : 2 ≤ smallRadiusCutoff L)
    (hsum : ∑ h ∈ H, truncatedShiftWeight (smallRadiusCutoff L) h ≤ C₀*L/4) :
    ((reducedShiftClasses (primorial (smallRadiusCutoff L))).card:ℝ) ≤
      2*((selectedShiftClasses H L C₀).card:ℝ) := by
  apply selected_half_of_shift_weights H L C₀ (truncatedShiftWeight (smallRadiusCutoff L)) hL hC
  · intro h hh
    have hbound := one_shift_class_weight_bound (smallRadiusCutoff L) h hK
    convert hbound using 1 <;> ring
  · exact hsum

#print axioms selected_half_of_truncated_weight_sum
#print axioms primorial_ratio_real_product
#print axioms one_shift_class_weight_bound
end PrimeShifts
