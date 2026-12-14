module
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Data.Nat.GCD.Basic
@[expose] public section

/-!
# Common divisors in the rough part of the linear sieve

For each potential common divisor r the absolute coefficient mass on
multiples of r loses a factor r. The sum of the squares of these bounds
over r > u costs at most 1/u. No distribution estimate for primes is used.
-/

namespace Goldbach
open Finset Real

noncomputable def roughDivisorMass (D r : ℕ) (c : ℕ → ℝ) :=
  ∑ d ∈ Icc 1 D, if r ∣ d then |c d| / (d:ℝ) else 0

theorem roughDivisorMass_nonneg (D r : ℕ) (c : ℕ → ℝ) :
    0 ≤ roughDivisorMass D r c := by
  exact sum_nonneg fun d _ => by split <;> positivity

theorem roughDivisorMass_le (D r : ℕ) (c : ℕ → ℝ) (B : ℝ)
    (hr : 0 < r) (hB : 0 ≤ B) (hc : ∀ d ∈ Icc 1 D, |c d| ≤ B) :
    roughDivisorMass D r c ≤ B * (1 + log D) / (r:ℝ) := by
  have hsub : (Icc 1 D).filter (r ∣ ·) ⊆ (Icc 1 D).image (fun i => i*r) := by
    intro d hd
    obtain ⟨hd,hrd⟩ := mem_filter.mp hd
    obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
    refine mem_image.mpr ⟨d/r,mem_Icc.mpr ⟨?_,(Nat.div_le_self _ _).trans hd₂⟩,
      Nat.div_mul_cancel hrd⟩
    exact (Nat.le_div_iff_mul_le hr).mpr (by rw [one_mul]; exact Nat.le_of_dvd hd₁ hrd)
  unfold roughDivisorMass
  rw [← sum_filter]
  calc
    _ ≤ ∑ d ∈ (Icc 1 D).filter (r ∣ ·), B / (d:ℝ) := by
      exact sum_le_sum fun d hd => div_le_div_of_nonneg_right (hc d (mem_filter.mp hd).1)
        (by positivity)
    _ ≤ ∑ d ∈ (Icc 1 D).image (fun i => i*r), B / (d:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = B * (harmonic D:ℝ) / (r:ℝ) := by
      rw [sum_image (fun i _ j _ he => Nat.eq_of_mul_eq_mul_right hr he)]
      simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
        mul_sum,sum_div,Nat.cast_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log D) hB) (by positivity)

theorem sum_roughDivisorMass_sq_le (D u : ℕ) (c : ℕ → ℝ) (B : ℝ)
    (hu : 0 < u) (hD : u ≤ D) (hB : 0 ≤ B) (hc : ∀ d ∈ Icc 1 D, |c d| ≤ B) :
    ∑ i ∈ Ico u D, (roughDivisorMass D (i+1) c)^2 ≤
      (B * (1 + log D))^2 / (u:ℝ) := by
  let T := B * (1 + log D)
  let f (i : ℕ) := -T^2 / (i:ℝ)
  calc
    _ ≤ ∑ i ∈ Ico u D, (f (i+1) - f i) := by
      apply sum_le_sum
      intro i hi
      have hi' : 0 < (i:ℝ) := by exact_mod_cast hu.trans_le (mem_Ico.mp hi).1
      refine (pow_le_pow_left₀ (roughDivisorMass_nonneg _ _ _)
        (roughDivisorMass_le D (i+1) c B (by omega) hB hc) 2).trans ?_
      change (T/((i+1:ℕ):ℝ))^2 ≤ _
      simp only [f,Nat.cast_add,Nat.cast_one]
      field_simp
      linarith only [sq_nonneg T]
    _ = f D - f u := sum_Ico_sub f hD
    _ ≤ _ := by
      change -T^2/(D:ℝ) - -T^2/(u:ℝ) ≤ T^2/(u:ℝ)
      simp only [neg_div,sub_neg_eq_add]
      exact add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))

end Goldbach
