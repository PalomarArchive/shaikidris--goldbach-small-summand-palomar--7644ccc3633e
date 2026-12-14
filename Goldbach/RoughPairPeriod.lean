module
public import Goldbach.RoughPairCRT
@[expose] public section

/-!
# Complete-period covariance of the rough divisor sum

The period need only contain the actual support of the coefficients.
No sign condition and no squarefree restriction on the weight is needed.
-/

namespace Goldbach
open Finset Real

noncomputable def roughDivisorSum (D : ℕ) (c : ℕ → ℝ) (n : ℕ) :=
  ∑ d ∈ Icc 1 D, if d ∣ n then c d else 0

theorem roughDivisorSum_mean (D Q : ℕ) (c : ℕ → ℝ) (hQ : 0 < Q)
    (hper : ∀ d ∈ Icc 1 D, c d ≠ 0 → d ∣ Q) :
    (∑ n ∈ range Q, roughDivisorSum D c n) / (Q:ℝ) = roughMean D c := by
  have hQ' : 0 < (Q:ℝ) := by exact_mod_cast hQ
  unfold roughDivisorSum roughMean
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro d hd
  by_cases hz : c d = 0
  · simp [hz]
  have hd₀ : 0 < d := (mem_Icc.mp hd).1
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd₀
  have hdQ := hper d hd hz
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hc : ((range Q).filter (d ∣ ·)).card = Q/d := by
    simpa only [Nat.modEq_zero_iff_dvd] using rough_residue_count Q d 0 hd₀ hdQ hd₀
  rw [hc,Nat.cast_div hdQ hd'.ne']
  field_simp

private theorem rough_pair_mean_entry (Q d e k : ℕ) (a b : ℝ)
    (hQ : 0 < Q) (hd : 0 < d) (he : 0 < e)
    (hdQ : a ≠ 0 → d ∣ Q) (heQ : b ≠ 0 → e ∣ Q) :
    (∑ n ∈ range Q, (if d ∣ n then a else 0) * (if e ∣ n+k then b else 0)) / (Q:ℝ) =
      if d.gcd e ∣ k then a*b/(d.lcm e:ℝ) else 0 := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have ht (n : ℕ) : (if d ∣ n then a else 0) * (if e ∣ n+k then b else 0) =
      if d ∣ n ∧ e ∣ n+k then a*b else 0 := by
    by_cases h : d ∣ n <;> by_cases h' : e ∣ n+k <;> simp [h,h']
  simp_rw [ht]
  rw [← sum_filter,sum_const,nsmul_eq_mul,rough_shift_count Q d e k hd he (hdQ ha) (heQ hb)]
  by_cases hg : d.gcd e ∣ k
  · have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
    have hm : 0 < (d.lcm e:ℝ) := by exact_mod_cast Nat.lcm_pos hd he
    rw [ite_eq_left hg,ite_eq_left hg,Nat.cast_div (Nat.lcm_dvd (hdQ ha) (heQ hb)) hm.ne']
    field_simp
  simp [hg]

theorem roughDivisorSum_pair_mean (D Q k : ℕ) (c : ℕ → ℝ) (hQ : 0 < Q)
    (hper : ∀ d ∈ Icc 1 D, c d ≠ 0 → d ∣ Q) :
    (∑ n ∈ range Q, roughDivisorSum D c n * roughDivisorSum D c (n+k)) / (Q:ℝ) =
      roughPairDensity D k c := by
  unfold roughDivisorSum roughPairDensity
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro d hd
  rw [sum_comm,sum_div]
  exact sum_congr rfl fun e he => rough_pair_mean_entry Q d e k _ _ hQ
    (mem_Icc.mp hd).1 (mem_Icc.mp he).1 (hper d hd) (hper e he)

theorem roughDivisorSum_covariance (D Q u k : ℕ) (c : ℕ → ℝ) (B : ℝ)
    (hQ : 0 < Q) (hper : ∀ d ∈ Icc 1 D, c d ≠ 0 → d ∣ Q)
    (hs : RoughDivisorSupport D u c) (hk : 0 < k) (hku : k ≤ u) (hD : u ≤ D)
    (hB : 0 ≤ B) (hc : ∀ d ∈ Icc 1 D, |c d| ≤ B) :
    |(∑ n ∈ range Q, roughDivisorSum D c n * roughDivisorSum D c (n+k)) / (Q:ℝ) -
      ((∑ n ∈ range Q, roughDivisorSum D c n) / (Q:ℝ))^2| ≤
      (B * (1 + log D))^2 / (u:ℝ) := by
  rw [roughDivisorSum_mean D Q c hQ hper,roughDivisorSum_pair_mean D Q k c hQ hper]
  exact roughPairDensity_bound D u k c B hs hk hku hD hB hc

end Goldbach
