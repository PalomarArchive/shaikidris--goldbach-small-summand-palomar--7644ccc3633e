module
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! # The primitive rational main term on the reduced residue classes -/

namespace Goldbach
open Finset ArithmeticFunction

/-- Möbius inversion for the local coprimality weight. -/
theorem rational_coprime_ite {q : ℕ} (hq : 0 < q) (j : ℕ) :
    (if j.Coprime q then (1:ℂ) else 0) =
      ∑ d ∈ q.divisors, if d ∣ j then (moebius d:ℂ) else 0 := by
  have hg : j.gcd q ≠ 0 := (Nat.gcd_pos_of_pos_right j hq).ne'
  have he : q.divisors.filter (· ∣ j) = (j.gcd q).divisors := by
    ext d
    simp only [mem_filter,Nat.mem_divisors]
    exact ⟨fun h => ⟨Nat.dvd_gcd h.2 h.1.1,hg⟩,
      fun h => ⟨⟨dvd_trans h.1 (Nat.gcd_dvd_right j q),hq.ne'⟩,
        dvd_trans h.1 (Nat.gcd_dvd_left j q)⟩⟩
  have hh : (∑ d ∈ (j.gcd q).divisors, moebius d) =
      if j.Coprime q then (1:ℤ) else 0 := by
    rw [← coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply]
  rw [← sum_filter,he,← Int.cast_sum,hh]
  split <;> simp

/-- Reindex divisible residues by their quotient. The zero residue
is counted once, including in modulus one. -/
theorem sum_dvd_residues {q d : ℕ} (hd : d ∣ q) (hd₀ : 0 < d) (f : ℕ → ℂ) :
    ∑ j ∈ (range q).filter (d ∣ ·), f j =
      ∑ i ∈ range (q/d), f (d*i) := by
  symm
  apply sum_nbij' (fun i => d*i) (fun j => j/d)
  · intro i hi
    have he := Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) hd₀
    rw [Nat.mul_div_cancel' hd] at he
    exact mem_filter.mpr ⟨mem_range.mpr he,dvd_mul_right _ _⟩
  · intro j hj
    obtain ⟨hl,hj⟩ := mem_filter.mp hj
    rw [mem_range] at hl ⊢
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    rwa [Nat.mul_div_cancel' hj,Nat.mul_div_cancel' hd]
  · intro i _
    exact Nat.mul_div_cancel_left _ hd₀
  · intro j hj
    exact Nat.mul_div_cancel' (mem_filter.mp hj).2
  · intro _ _
    rfl

/-- For every additive phase of exact period q, the complete sum
over units is μ(q). This includes imprimitive square moduli by cancellation. -/
theorem rational_reduced_residue_sum {q : ℕ} (hq : 0 < q) (f : ℕ → ℂ)
    (hadd : ∀ i j, f (i+j) = f i * f j)
    (hker : ∀ i, f i = 1 ↔ q ∣ i) :
    ∑ j ∈ (range q).filter (fun j => j.Coprime q), f j = (moebius q:ℂ) := by
  have h₀ : f 0 = 1 := (hker _).mpr (dvd_zero _)
  have hm (j : ℕ) :
      (if j.Coprime q then f j else 0) =
        ∑ d ∈ q.divisors, if d ∣ j then (moebius d:ℂ) * f j else 0 := by
    simpa only [ite_mul,one_mul,zero_mul,sum_mul] using
      congrArg (· * f j) (rational_coprime_ite hq j)
  rw [sum_filter]
  simp_rw [hm]
  rw [sum_comm,sum_eq_single_of_mem q (Nat.mem_divisors_self _ hq.ne')]
  · rw [← sum_filter,sum_dvd_residues (dvd_refl q) hq,Nat.div_self hq]
    simp [h₀]
  intro d hd hne
  have hd₀ := Nat.pos_of_mem_divisors hd
  have hdq := (Nat.mem_divisors.mp hd).1
  have hfd : f d ≠ 1 := fun h => hne (Nat.dvd_antisymm hdq ((hker _).mp h))
  have he : (∑ i ∈ range (q/d), f (d*i)) * (f d-1) = 0 := by
    rw [sum_mul]
    have ht (i : ℕ) : f (d*i) * (f d-1) = f (d*(i+1))-f (d*i) := by
      rw [mul_sub,mul_one,Nat.mul_succ,hadd]
    simp_rw [ht]
    rw [sum_range_sub (fun i => f (d*i)),Nat.mul_div_cancel' hdq,Nat.mul_zero,h₀,
      (hker q).mpr (dvd_refl q),sub_self]
  rw [← sum_filter,← mul_sum,sum_dvd_residues hdq hd₀,(mul_eq_zero.mp he).resolve_right
    (sub_ne_zero.mpr hfd),mul_zero]

end Goldbach
