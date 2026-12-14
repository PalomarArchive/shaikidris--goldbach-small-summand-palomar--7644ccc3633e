module
public import Goldbach.BackwardWindowTransfer
public import Goldbach.BackwardWindowScales
public import Goldbach.BackwardWindowCost
public import GoldbachMangoldtUniformity
public import PrimeWindowClasses

@[expose] public section

/-! # The prescribed backward prime window from the Dirichlet critical line -/

namespace Goldbach
open Real Finset Filter PrimeShifts
open scoped Topology

/-- Every fixed reduced class, with the exact floor and both endpoints.
The truncation height X^(2/3) allows every fixed exponent above 1/3. -/
theorem backwardWindowMeanSquare_grh (hg : DirichletGRH)
    {η : ℝ} (hη : 1/3 < η) (hη' : η < 3/4) :
    BackwardWindowMeanSquare (3/4) η := by
  intro W a hW ha
  have ha' : (a%W).Coprime W := by
    rw [Nat.Coprime,← Nat.gcd_rec,Nat.gcd_comm]
    exact ha
  obtain ⟨C,hC,h⟩ := window_prime_energy_grh hg
  have hlim : Tendsto (fun X : ℝ => 2*C*backwardWindowRate η X +
      16 * (X^(3/4:ℝ)/X)^2) atTop (𝓝 0) := by
    have hv : Tendsto (fun X : ℝ => X^(3/4:ℝ)/X) atTop (𝓝 0) := by
      refine (tendsto_rpow_neg_atTop (show (0:ℝ)<1/4 by norm_num)).congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
      rw [show (-(1/4):ℝ) = 3/4-1 by norm_num,rpow_sub hx,rpow_one]
    simpa only [zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,add_zero] using
      ((backward_window_rate_limit hη).const_mul (2*C)).add ((hv.pow 2).const_mul 16)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [backward_grid_eventually (by linarith : 0 < η) hη',
    eventually_ge_atTop (2*(W:ℝ))] with X hx hq
  obtain ⟨hx,hy,hs,hlo,hhi,hoff,hlen,hg'⟩ := hx
  have hx₀ := zero_lt_one.trans_le hx
  have he := h hg' W (a%W) (by linarith) (Nat.mod_lt _ hW) ha'
  dsimp only
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (backward_window_energy_transfer hx₀ hy hs hg'.positive hhi hoff W (a%W) he).trans ?_
  refine add_le_add ?_ le_rfl
  have hu : 1 ≤ 3*X/4 := by linarith [hg'.large]
  have hm := backward_window_cost_bound hu (by linarith : 3*X/4 ≤ X) hlen hlo
  have hp := hg'.positive
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hC.le)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

/-- All three conclusions of Theorem 1, isolating the remaining
uniformity of the short von Mangoldt model. -/
theorem goldbachSmallSummand_asymptotic_grh_of_mangoldtModel (hg : DirichletGRH)
    {η : ℝ} (hη : 1/3 < η) (hη' : η < 3/4)
    (hModel : MangoldtModelU2Uniformity) :
    Tendsto (fun X : ℝ => goldbachPairMoment X (X ^ (3/4:ℝ)) ⌊X ^ η⌋₊)
      atTop (𝓝 goldbachConst) ∧
    Tendsto (fun X : ℝ => (exceptionalEvenCount X (X ^ (3/4:ℝ)) ⌊X ^ η⌋₊ : ℝ) / X ^ (3/4:ℝ))
      atTop (𝓝 0) ∧
    Tendsto (fun X : ℝ =>
      blockL2Sq X (X ^ (3/4:ℝ)) fun n =>
        (Real.log X / ((oddPrimesUpTo ⌊X ^ η⌋₊).card : ℝ)) *
          (smallGoldbachCount ⌊X ^ η⌋₊ n : ℝ) - singularSeries n)
      atTop (𝓝 0) :=
  goldbachSmallSummand_asymptotic_of_windowAndMangoldtModel
    (by norm_num) (by norm_num) (by linarith) hη'
    (backwardWindowMeanSquare_grh hg hη hη') hModel

end Goldbach
