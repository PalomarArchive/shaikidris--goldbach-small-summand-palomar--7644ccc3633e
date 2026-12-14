module
public import MomentCoefficients
@[expose] public section
namespace PrimeShifts
open Finset

/-- With M=K/Λ and Λ ≥ 4r, the (A.2) recurrence contracts by
one half on the last floor(K/2) levels. -/
theorem moment_recurrence_half_contraction (K j : ℕ) (a : ℕ → ℝ) (r Λ : ℝ)
    (ha : 0 ≤ a j) (hΛ : 0 < Λ) (hbudget : 4*r ≤ Λ)
    (hj : K-K/2 ≤ j) (hrec : ((j+1:ℕ):ℝ) * a (j+1) ≤ r * a j) :
    a (j+1) * ((K:ℝ)/Λ)^(j+1) ≤ (a j * ((K:ℝ)/Λ)^j) / 2 := by
  have hK : (0:ℝ) ≤ K := by positivity
  have hjhalfN : K ≤ 2*(j+1) := by omega
  have hjhalf : (K:ℝ) ≤ 2*((j+1:ℕ):ℝ) := by exact_mod_cast hjhalfN
  have hprod : 4*(r*(K:ℝ)) ≤ Λ*(K:ℝ) := by nlinarith
  have hprod2 : Λ*(K:ℝ) ≤ Λ*(2*((j+1:ℕ):ℝ)) :=
    mul_le_mul_of_nonneg_left hjhalf hΛ.le
  have hfactor : r*((K:ℝ)/Λ) ≤ ((j+1:ℕ):ℝ)/2 := by
    have hh := hprod.trans hprod2
    have ht : (r*(K:ℝ)*2)/Λ ≤ ((j+1:ℕ):ℝ) := by
      apply (div_le_iff₀ hΛ).2
      nlinarith
    calc
      r*((K:ℝ)/Λ) = ((r*(K:ℝ)*2)/Λ)/2 := by ring
      _ ≤ ((j+1:ℕ):ℝ)/2 := div_le_div_of_nonneg_right ht (by norm_num)
  have hp : 0 ≤ ((K:ℝ)/Λ)^j := pow_nonneg (div_nonneg hK hΛ.le) _
  have hM : 0 ≤ (K:ℝ)/Λ := div_nonneg hK hΛ.le
  have h1 := mul_le_mul_of_nonneg_right hrec (mul_nonneg hM hp)
  have h2 := mul_le_mul_of_nonneg_right hfactor (mul_nonneg ha hp)
  have hjpos : (0:ℝ) < ((j+1:ℕ):ℝ) := by positivity
  rw [pow_succ]
  nlinarith

/-- The actual class-averaged binomial coefficients satisfy the geometric
tail used by the cancellation construction. -/
theorem moment_binomial_terminal_tail {ι : Type*} (S : Finset ι)
    (weight : ι → ℝ) (count : ι → ℕ) (k K : ℕ) (b Λ : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ weight i) (hb : 0 ≤ b)
    (hk : ∀ i ∈ S, count i ≤ k) (hΛ : 0 < Λ) (hbudget : 4*((k:ℝ)*b) ≤ Λ) :
    let a := fun j : ℕ => b^j * ∑ i ∈ S, weight i * (Nat.choose (count i) j : ℝ)
    let M := (K:ℝ)/Λ
    a K * M^K ≤ (1/2:ℝ)^(K/2) * ∑ j ∈ range (K+1), a j * M^j := by
  classical
  dsimp only
  let a := fun j : ℕ => b^j * ∑ i ∈ S, weight i * (Nat.choose (count i) j : ℝ)
  have ha (j : ℕ) : 0 ≤ a j := by
    dsimp [a]
    apply mul_nonneg (pow_nonneg hb _) (Finset.sum_nonneg ?_)
    intro i hi
    exact mul_nonneg (hw i hi) (by positivity)
  apply moment_terminal_geometric_tail K a (fun j => ((K:ℝ)/Λ)^j)
    (fun j _ => ha j) (fun j _ => pow_nonneg (div_nonneg (by positivity) hΛ.le) _) ?_
  intro j hj hjK
  exact moment_recurrence_half_contraction K j a ((k:ℝ)*b) Λ (ha j) hΛ hbudget hj
    (moment_coefficient_recurrence S weight count k j b hw hb hk)

#print axioms moment_binomial_terminal_tail
#print axioms moment_recurrence_half_contraction
end PrimeShifts
