module
public import Goldbach.RoughDivisorMass
@[expose] public section

/-!
# Complete pair density for a truncated rough divisor weight

A nontrivial divisor on the support exceeds u. For 0 < k ≤ u every
noncoprime contribution vanishes in the shifted density. Charge its
contribution to the product of the means to the actual gcd.
-/

namespace Goldbach
open Finset Real

def RoughDivisorSupport (D u : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ d ∈ Icc 1 D, c d ≠ 0 → ∀ r : ℕ, r ∣ d → r ≠ 1 → u < r

noncomputable def roughMean (D : ℕ) (c : ℕ → ℝ) := ∑ d ∈ Icc 1 D, c d/(d:ℝ)

noncomputable def roughPairDensity (D k : ℕ) (c : ℕ → ℝ) :=
  ∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D,
    if d.gcd e ∣ k then c d * c e / (d.lcm e:ℝ) else 0

private theorem rough_pair_term (D u k : ℕ) (c : ℕ → ℝ) (hs : RoughDivisorSupport D u c)
    (hk : 0 < k) (hku : k ≤ u) (d e : ℕ) (hd : d ∈ Icc 1 D) :
    |(if d.gcd e ∣ k then c d*c e/(d.lcm e:ℝ) else 0) - c d/d*(c e/e)| ≤
    ∑ i ∈ Ico u D, (if i+1 ∣ d then |c d|/(d:ℝ) else 0) *
      (if i+1 ∣ e then |c e|/(e:ℝ) else 0) := by
  have hn (i : ℕ) : 0 ≤ (if i+1 ∣ d then |c d|/(d:ℝ) else 0) *
      (if i+1 ∣ e then |c e|/(e:ℝ) else 0) := by split_ifs <;> positivity
  by_cases hz : c d = 0
  · simp [hz]
  by_cases he : d.Coprime e
  · rw [ite_eq_left (by rw [he.gcd_eq_one]; exact one_dvd _),he.lcm_eq_mul,Nat.cast_mul,
      ← div_mul_div_comm, sub_self,abs_zero]
    exact sum_nonneg fun i _ => hn i
  have hg := hs d hd hz _ (Nat.gcd_dvd_left d e) (mt Nat.coprime_iff_gcd_eq_one.mpr he)
  have hm := (Nat.le_of_dvd (mem_Icc.mp hd).1 (Nat.gcd_dvd_left d e)).trans (mem_Icc.mp hd).2
  have hnd : ¬d.gcd e ∣ k := fun h => (hg.trans_le (Nat.le_of_dvd hk h)).not_ge hku
  have hi : d.gcd e - 1 ∈ Ico u D := mem_Ico.mpr (by omega)
  refine le_trans ?_ (single_le_sum (fun i _ => hn i) hi)
  rw [ite_eq_right hnd,zero_sub,abs_neg,abs_mul,abs_div,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) e),
    show d.gcd e - 1 + 1 = d.gcd e by omega,ite_eq_left (Nat.gcd_dvd_left d e),
    ite_eq_left (Nat.gcd_dvd_right d e)]

theorem roughPairDensity_deviation (D u k : ℕ) (c : ℕ → ℝ)
    (hs : RoughDivisorSupport D u c) (hk : 0 < k) (hku : k ≤ u) :
    |roughPairDensity D k c - roughMean D c ^ 2| ≤
      ∑ i ∈ Ico u D, (roughDivisorMass D (i+1) c)^2 := by
  unfold roughPairDensity roughMean
  rw [sq,sum_mul]
  simp only [mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D, ∑ i ∈ Ico u D,
        (if i+1 ∣ d then |c d|/(d:ℝ) else 0) *
        (if i+1 ∣ e then |c e|/(e:ℝ) else 0) := by
      exact sum_le_sum fun d hd => (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun e _ => rough_pair_term D u k c hs hk hku d e hd)
    _ = _ := by
      unfold roughDivisorMass
      simp only [sq,sum_mul,mul_sum]
      rw [sum_comm (s := Ico u D)]
      apply sum_congr rfl
      intro d _
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem roughPairDensity_bound (D u k : ℕ) (c : ℕ → ℝ) (B : ℝ)
    (hs : RoughDivisorSupport D u c) (hk : 0 < k) (hku : k ≤ u) (hD : u ≤ D)
    (hB : 0 ≤ B) (hc : ∀ d ∈ Icc 1 D, |c d| ≤ B) :
    |roughPairDensity D k c - roughMean D c ^ 2| ≤
      (B * (1 + log D))^2 / (u:ℝ) :=
  (roughPairDensity_deviation D u k c hs hk hku).trans
    (sum_roughDivisorMass_sq_le D u c B (hk.trans_le hku) hD hB hc)

end Goldbach
