module
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic
@[expose] public section

namespace PrimeShifts

open Finset

/-- A finite Euler-product comparison valid even when a factor vanishes.
The bound controls each partial product uniformly by the same majorant. -/
theorem norm_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (f g : ι → ℂ) :
    ‖(∏ i ∈ S, f i) - ∏ i ∈ S, g i‖ ≤
      (∑ i ∈ S, ‖f i - g i‖) *
        ∏ i ∈ S, (1 + ‖f i - 1‖ + ‖g i - 1‖) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      Finset.prod_insert ha]
    have hn : ‖∏ i ∈ S, g i‖ ≤ ∏ i ∈ S, (1 + ‖f i - 1‖ + ‖g i - 1‖) := by
      calc
        _ ≤ ∏ i ∈ S, ‖g i‖ := Finset.norm_prod_le S g
        _ ≤ _ := by
          apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg (g i))
          intro i _
          have h := norm_add_le (g i - 1) (1 : ℂ)
          simp only [sub_add_cancel, norm_one] at h
          linarith [norm_nonneg (f i - 1)]
    have hP : 0 ≤ ∏ i ∈ S, (1 + ‖f i - 1‖ + ‖g i - 1‖) :=
      Finset.prod_nonneg (fun i _ => by positivity)
    have hS : 0 ≤ ∑ i ∈ S, ‖f i - g i‖ := Finset.sum_nonneg (fun i _ => norm_nonneg _)
    have hdec :
        f a * (∏ i ∈ S, f i) - g a * (∏ i ∈ S, g i) =
          f a * ((∏ i ∈ S, f i) - ∏ i ∈ S, g i) +
            (f a - g a) * (∏ i ∈ S, g i) := by ring
    rw [hdec]
    calc
      _ ≤ ‖f a * ((∏ i ∈ S, f i) - ∏ i ∈ S, g i)‖ +
          ‖(f a - g a) * (∏ i ∈ S, g i)‖ := norm_add_le _ _
      _ = ‖f a‖ * ‖(∏ i ∈ S, f i) - ∏ i ∈ S, g i‖ +
          ‖f a - g a‖ * ‖∏ i ∈ S, g i‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖f a‖ * ((∑ i ∈ S, ‖f i - g i‖) *
            ∏ i ∈ S, (1 + ‖f i - 1‖ + ‖g i - 1‖)) +
          ‖f a - g a‖ * (∏ i ∈ S, (1 + ‖f i - 1‖ + ‖g i - 1‖)) :=
        add_le_add (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
      _ ≤ (‖f a - g a‖ + ∑ i ∈ S, ‖f i - g i‖) *
          ((1 + ‖f a - 1‖ + ‖g a - 1‖) * ∏ i ∈ S, (1 + ‖f i - 1‖ + ‖g i - 1‖)) := by
        have hf : ‖f a‖ ≤ 1 + ‖f a - 1‖ := by
          have h := norm_add_le (f a - 1) (1 : ℂ)
          rw [sub_add_cancel, norm_one] at h
          linarith
        have ha1 : ‖f a‖ ≤ 1 + ‖f a - 1‖ + ‖g a - 1‖ := by
          linarith [norm_nonneg (g a - 1)]
        have ha2 : (1 : ℝ) ≤ 1 + ‖f a - 1‖ + ‖g a - 1‖ := by linarith [norm_nonneg (f a - 1), norm_nonneg (g a - 1)]
        have hsum : ‖f a‖ * (∑ i ∈ S, ‖f i - g i‖) + ‖f a - g a‖ ≤
            (‖f a - g a‖ + ∑ i ∈ S, ‖f i - g i‖) *
              (1 + ‖f a - 1‖ + ‖g a - 1‖) := by
          have h1 := mul_le_mul_of_nonneg_right ha1 hS
          have h2 := mul_le_mul_of_nonneg_left ha2 (norm_nonneg (f a - g a))
          nlinarith
        have := mul_le_mul_of_nonneg_right hsum hP
        nlinarith


/-- Uniform exponential comparison for finite Euler products. Its sum of
deviations permits singular factors equal to zero. -/
theorem norm_prod_sub_prod_le_exp {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (f g : ι → ℂ) :
    ‖(∏ i ∈ S, f i) - ∏ i ∈ S, g i‖ ≤
      (∑ i ∈ S, ‖f i - g i‖) *
        Real.exp (∑ i ∈ S, (‖f i - 1‖ + ‖g i - 1‖)) := by
  refine (norm_prod_sub_prod_le S f g).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg (fun i _ => norm_nonneg _))
  calc
    _ ≤ ∏ i ∈ S, Real.exp (‖f i - 1‖ + ‖g i - 1‖) := by
      apply Finset.prod_le_prod₀ (fun i _ => by positivity)
      intro i _
      linarith [Real.add_one_le_exp (‖f i - 1‖ + ‖g i - 1‖)]
    _ = _ := by rw [Real.exp_sum]


/-- Passage to Euler products under summable deviations and errors. -/
theorem norm_hasProd_sub_hasProd_le_exp
    (f g : ℕ → ℂ) (F G : ℂ) (U V : ℝ)
    (hf : HasProd f F) (hg : HasProd g G)
    (hu : HasSum (fun i => ‖f i - g i‖) U)
    (hv : HasSum (fun i => ‖f i - 1‖ + ‖g i - 1‖) V) :
    ‖F - G‖ ≤ U * Real.exp V := by
  apply le_of_tendsto_of_tendsto'
    ((hf.tendsto_prod_nat.sub hg.tendsto_prod_nat).norm)
    (hu.tendsto_sum_nat.mul (Real.continuous_exp.continuousAt.tendsto.comp hv.tendsto_sum_nat))
  intro n
  exact norm_prod_sub_prod_le_exp (Finset.range n) f g

#print axioms norm_hasProd_sub_hasProd_le_exp
#print axioms norm_prod_sub_prod_le
#print axioms norm_prod_sub_prod_le_exp

end PrimeShifts
