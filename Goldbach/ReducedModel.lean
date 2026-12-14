module
public import Goldbach.PeriodInterval
public import Goldbach.RationalPhaseApprox
public import Goldbach.RationalArcTotient
public import Goldbach.RationalResidues
public import Goldbach.RationalModelUniformity
public import Mathlib.Data.Nat.Squarefree

@[expose] public section

/-! # The primorial model on and off the rational denominators it contains -/

namespace Goldbach
open Finset ArithmeticFunction

noncomputable def reducedModel (W j : ℕ) : ℂ :=
  if j.Coprime W then (W:ℂ)/W.totient else 0

theorem reducedModel_period (W : ℕ) : Function.Periodic (reducedModel W) W := by
  intro i
  simp only [reducedModel,Nat.coprime_add_self_left]

theorem reducedModel_bound (W i : ℕ) {f : ℕ → ℂ} (hf : ∀ j, ‖f j‖ ≤ 1) :
    ‖reducedModel W i * f i‖ ≤ (W:ℝ)/W.totient := by
  rw [norm_mul]
  unfold reducedModel
  split
  · rw [norm_div,Complex.norm_natCast,Complex.norm_natCast]
    exact mul_le_of_le_one_right (by positivity) (hf i)
  · rw [norm_zero,zero_mul]
    positivity

theorem reducedModel_complete {W : ℕ} (hW : 0 < W) {f : ℕ → ℂ}
    (hf : Function.Periodic f W) (hn : ∀ j, ‖f j‖ ≤ 1) (n : ℕ) :
    ‖(∑ j ∈ Ioc 0 n, reducedModel W j * f j) -
      (n:ℂ)/W.totient * ∑ j ∈ (range W).filter (fun j => j.Coprime W), f j‖ ≤
      2*W*((W:ℝ)/W.totient) := by
  have hper : Function.Periodic (fun j => reducedModel W j * f j) W :=
    fun i => congrArg₂ (· * ·) (reducedModel_period W i) (hf i)
  have he : (∑ j ∈ range W, reducedModel W j * f j) =
      (W:ℂ)/W.totient * ∑ j ∈ (range W).filter (fun j => j.Coprime W), f j := by
    rw [sum_filter,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold reducedModel
    split <;> simp
  have ht := period_interval_error hW (by positivity : 0 ≤ (W:ℝ)/W.totient)
    hper (fun i => reducedModel_bound W i hn) n
  have hw : (W:ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  rw [he,← mul_assoc,← mul_div_assoc,div_mul_cancel₀ _ hw] at ht
  exact ht

theorem reducedModel_off {W q : ℕ} (hW : 0 < W) (hq : 0 < q) (hbad : ¬ q ∣ W)
    {f : ℕ → ℂ} (hf : Function.Periodic f q) (hn : ∀ j, ‖f j‖ ≤ 1)
    (hadd : ∀ i j, f (i+j) = f i * f j) (hker : ∀ i, f i = 1 ↔ q ∣ i) (n : ℕ) :
    ‖∑ j ∈ Ioc 0 n, reducedModel W j * f j‖ ≤ 2*((q*W:ℕ):ℝ)*((W:ℝ)/W.totient) := by
  have hp : Function.Periodic f (q*W) := by
    rw [Nat.mul_comm]
    exact hf.nat_mul W
  have hper : Function.Periodic (fun j => reducedModel W j * f j) (q*W) := by
    intro i
    exact congrArg₂ (· * ·) ((reducedModel_period W).nat_mul q i) (hp i)
  have hz : ∑ j ∈ range (q*W), reducedModel W j * f j = 0 := by
    refine period_zero_of_rotation (s := W) hper (mt (hker W).mp hbad) ?_
    intro i
    rw [hadd,Nat.add_comm W i,reducedModel_period W i]
    ring
  have ht := period_interval_error (Nat.mul_pos hq hW)
    (by positivity : 0 ≤ (W:ℝ)/W.totient) hper (fun i => reducedModel_bound W i hn) n
  rwa [hz,mul_zero,sub_zero] at ht

theorem missing_denominator_large {w q : ℕ} (hbad : ¬ q ∣ primorial w)
    (hm : moebius q ≠ 0) : w ≤ q := by
  by_contra! h
  apply hbad
  have he := Nat.prod_primeFactors_of_squarefree (moebius_ne_zero_iff_squarefree.mp hm)
  calc
    q = ∏ p ∈ q.primeFactors, p := he.symm
    _ ∣ primorial w := by
      apply prod_dvd_prod_of_subset
      intro p hp
      obtain ⟨hp₁,hp₂,hp₃⟩ := Nat.mem_primeFactors.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero hp₃) hp₂).trans_lt h),hp₁⟩

theorem rational_main_fourth {q : ℕ} (hq : 0 < q) :
    ‖(moebius q:ℂ)/q.totient‖^4 * (q:ℝ)^3 ≤ (27:ℝ)^4 := by
  have hm : ‖(moebius q:ℂ)‖ ≤ 1 := by
    rcases moebius_eq_or q with h|h|h <;> simp [h]
  have hp := Nat.totient_pos.mpr hq
  have hp' : 0 < (q.totient:ℝ) := by exact_mod_cast hp
  rw [norm_div,Complex.norm_natCast,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ 1 ^ 4 * (q:ℝ)^3 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hm 4) (by positivity)
    _ ≤ _ := by
      rw [one_pow,one_mul]
      exact_mod_cast totient_fourth_dominates_cube q

end Goldbach
