module
public import Mathlib
@[expose] public section
namespace GoldbachEvenClasses
open Finset

/-- Positive m-tuples with product at most N are bounded by N times the
mth power of the Nth harmonic number. -/
theorem product_cutoff_tuple_card (m N : ℕ) (T : Finset (Fin m → ℕ))
    (hpos : ∀ d ∈ T, ∀ i, 1 ≤ d i)
    (hprod : ∀ d ∈ T, (∏ i, d i) ≤ N) :
    (T.card:ℝ) ≤ (N:ℝ) * (∑ k ∈ Finset.Icc 1 N, (k:ℝ)⁻¹)^m := by
  classical
  let U := Fintype.piFinset (fun _ : Fin m => Finset.Icc 1 N)
  have hsub : T ⊆ U := by
    intro d hd
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Finset.mem_Icc.mpr
    refine ⟨hpos d hd i, ?_⟩
    have hp : 0 < ∏ i, d i := Finset.prod_pos (fun i _ => hpos d hd i)
    exact (Nat.le_of_dvd hp (Finset.dvd_prod_of_mem d (Finset.mem_univ i))).trans (hprod d hd)
  have hw : ∀ d ∈ T, (1:ℝ) ≤ (N:ℝ)*∏ i, (d i:ℝ)⁻¹ := by
    intro d hd
    have hp : (0:ℝ) < ∏ i, (d i:ℝ) := by
      apply Finset.prod_pos
      intro i hi
      exact_mod_cast hpos d hd i
    have hn : (∏ i, (d i:ℝ)) ≤ N := by exact_mod_cast hprod d hd
    rw [Finset.prod_inv_distrib, ← div_eq_mul_inv]
    exact (le_div_iff₀ hp).2 (by simpa using hn)
  calc
    (T.card:ℝ) = ∑ _d ∈ T, (1:ℝ) := by simp
    _ ≤ ∑ d ∈ T, (N:ℝ)*∏ i, (d i:ℝ)⁻¹ := Finset.sum_le_sum hw
    _ ≤ ∑ d ∈ U, (N:ℝ)*∏ i, (d i:ℝ)⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro d hd hn
      positivity
    _ = (N:ℝ) * (∑ k ∈ Finset.Icc 1 N, (k:ℝ)⁻¹)^m := by
      rw [← Finset.mul_sum, Finset.sum_pow']

/-- Standard harmonic comparison gives the product-cutoff count
N(1+log N)^m. -/
theorem product_cutoff_tuple_card_log (m N : ℕ) (T : Finset (Fin m → ℕ))
    (hpos : ∀ d ∈ T, ∀ i, 1 ≤ d i)
    (hprod : ∀ d ∈ T, (∏ i, d i) ≤ N) :
    (T.card:ℝ) ≤ (N:ℝ) * (1+Real.log N)^m := by
  have hh : (∑ k ∈ Finset.Icc 1 N, (k:ℝ)⁻¹) ≤ 1+Real.log N := by
    have hh := harmonic_le_one_add_log N
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using hh
  have hs : 0 ≤ ∑ k ∈ Finset.Icc 1 N, (k:ℝ)⁻¹ := by positivity
  exact (product_cutoff_tuple_card m N T hpos hprod).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hh m) (by positivity))

#print axioms product_cutoff_tuple_card
#print axioms product_cutoff_tuple_card_log
end GoldbachEvenClasses
